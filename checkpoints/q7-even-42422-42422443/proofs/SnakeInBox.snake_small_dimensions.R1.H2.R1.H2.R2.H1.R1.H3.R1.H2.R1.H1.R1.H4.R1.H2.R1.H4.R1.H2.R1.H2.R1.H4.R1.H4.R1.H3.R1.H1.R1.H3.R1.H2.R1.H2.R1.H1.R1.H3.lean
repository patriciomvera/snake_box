import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s28744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457325) (lf 8191345257408394657840) (lf 155653)) (node (lf 106113677910169) (lf 8486403080700132130846) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 891816092325429308) (lf 12953575611) (lf 12953575611)) (node (lf 7449927779) (lf 792723697592205326) (lf 7449927779) (lf 7449927779))) (node (node (lf 1155211) (lf 3260783) (lf 1155211) (lf 1155211)) (node (lf 101716705222793) (lf 9150485875051465343020) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646791) (lf 6051252706886319079432) (lf 1646791) (lf 1646791)) (node (lf 1958125) (lf 8781370836397368541204) (lf 1958125) (lf 1958125))) (node (node (lf 10268893319) (lf 783718703467708456) (lf 10268893319) (lf 10268893319)) (node (lf 12953460905) (lf 9150611991234194735176) (lf 12953460905) (lf 12953460905)) (node (lf 1108007568553951430) (lf 990868890009583628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708437688) (lf 8781541976481743814682) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397525) (lf 6641539518842936737816) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751533025091634) (lf 135799618306062) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1826911) (lf 9445525676248111906828) (lf 1826911) (lf 1826911)) (node (lf 14167680482238421467232) (lf 122056797306916) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1204363) (lf 3473729) (lf 1062970465587003480) (lf 1204363)) (node (lf 29140078370853) (lf 9150395800859894513704) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241712) (lf 6051162634893771505672) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912811049) (lf 17180917774) (lf 6912811049) (lf 6912811049))) (node (node (lf 3288604687) (lf 3375485) (lf 3288604687) (lf 3288604687)) (node (lf 59926403915789) (lf 8486340039101441851438) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491869834) (lf 8707601867903835865096) (lf 128657491869834) (lf 128657491869834)) (node (lf 2007219) (lf 8707655917696434176020) (lf 2007219) (lf 2007219))) (node (node (lf 84628054252200188107210772) (lf 1116988374428614702) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 9150621011627589025888) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332377) (lf 9445399575458545303564) (lf 53332287332377) (lf 53332287332377)) (node (lf 9372081034554964132026) (lf 6493992592248802672672) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572181645) (lf 9298023787849274884120) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064438813) (lf 120958292295694) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579551) (lf 1152998479011446796) (lf 140202699579551) (lf 140202699579551)) (node (lf 9482770506747171569856) (lf 8781641061171104284708) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1155205) (lf 3227993) (lf 1155205) (lf 1155205)) (node (lf 125905424130181) (lf 8265096200508301541416) (lf 125905424130181) (lf 125905424130181)) (node (lf 7121298999747529801888) (lf 792708304429236232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040943843) (lf 1153030364848504846) (lf 16040943843) (lf 16040943843))) (node (node (lf 46731190542357) (lf 864774700667502616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062952877763625100) (lf 9371846808334429126708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845519) (lf 8707655911099364409352) (lf 16040845519) (lf 16040845519)) (node (lf 8121131061) (lf 87971265249306) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590831888008332066826) (lf 1135012668542779456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023609) (lf 12013600776) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 7305631306099873546252) (lf 14967087323) (lf 14967087323)) (node (lf 139104664527037) (lf 6936768493214165762080) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614550798358) (lf 9371972893730832941080) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399665325) (lf 806234503990509600) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010280481) (lf 846758097832804366) (lf 70925010280481) (lf 70925010280481)) (node (lf 3326221) (lf 140750105870396) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899151881) (lf 3440993) (lf 4899151881) (lf 4899151881)) (node (lf 11745419427) (lf 8486285994806401679404) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848834) (lf 666607517547266056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135037413930598572) (lf 5903651739295679725588) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235077) (lf 1026906486276390940) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288719405) (lf 9298167925027583557696) (lf 3288719405) (lf 3288719405)) (node (lf 64327672078421) (lf 8707854069482969071624) (lf 64327672078421) (lf 64327672078421)) (node (lf 1040503) (lf 130852219371546) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 1135030260728823904) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 806241099718197260) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715726983196) (lf 96766418878476) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445881521099734106334) (lf 999887084515426336) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342749209) (lf 8486403079600620503068) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 1153057305031344160) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 999883785980035086) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 140752387571806) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 8781650074967428808752) (lf 155659)) (node (lf 123705863938201) (lf 9371981904228622581790) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 990900781685899334) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 999889283538255886) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017453136196747268) (lf 3359091) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 828755251310133384) (lf 9298122878036193493036) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 630851) (lf 7305631303900850290696) (lf 630851) (lf 630851)) (node (lf 2105581) (lf 8191093040436098662420) (lf 2105581) (lf 2105581))) (node (node (lf 10671546503) (lf 810742500255236140) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 9371981927318366765128) (lf 417827) (lf 417827)) (node (lf 53332287348821) (lf 5682263784414951669772) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615707) (lf 1062934181703254042) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 9297870665461944008728) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004373065261234) (lf 135800423710734) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 8707709956493916209164) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002305) (lf 7305703376888051138596) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 872488965) (lf 3211591) (lf 8781650099156684619868) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 8265006128515753967656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228420168508112928) (lf 7305541231908302716936) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8120770601) (lf 999895880608120846) (lf 8120770601) (lf 8120770601))) (node (node (lf 3288604681) (lf 3539325) (lf 3288604681) (lf 3288604681)) (node (lf 97318390243469) (lf 8486403089496225153070) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 103363220307976) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8707754996888236507156) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929289) (lf 1008905281906409524) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 9372081019704308629600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 6493947545257412608012) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889492573) (lf 8707601881097975398432) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8117288054694580748428) (lf 8486403077401597247512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 129754385448974) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161129118) (lf 9445723834631716569100) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3514795) (lf 108863462883376) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 8412724196293774934056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602263833815416992) (lf 990866690986328072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68726792429613) (lf 130849266401294) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980732527781374738436) (lf 1026904287253135384) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 61026049777679) (lf 9298023806540972556346) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034073288) (lf 8781496930589865377800) (lf 15034073288) (lf 15034073288)) (node (lf 7852564533) (lf 8117288053041151606810) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043492070650799079562) (lf 1117002668079775816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564839) (lf 1112485874110955528) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 8707583855704349605900) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345131196) (lf 8191147090228696973344) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606352326807) (lf 8486258964412544385052) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 846775146974248992) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976316444704) (lf 999880487445102606) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 3440913) (lf 130855172161606) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92919001325701) (lf 3211625) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 7084360466799689891884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 9445399573259522048008) (lf 127008023109831) (lf 127008023109831)) (node (lf 13503584176538450182222) (lf 7305604288900155785236) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6641530511650192507012) (lf 774706006654812190) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 9298194946625347829824) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 8781650052977196253192) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 792718202718519322) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477269) (lf 1135032459752079460) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639529) (lf 891811141905858572) (lf 8120639529) (lf 8120639529)) (node (lf 123709890978005) (lf 120955675049996) (lf 123709890978005) (lf 123709890978005)) (node (lf 9408965512754617893054) (lf 8707854082677108604960) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 53330676293663) (lf 9150593952646429409308) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 999897534573559844) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1053968771944571042) (lf 738678302235164686) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3277083) (lf 846773492874969136) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 8781641074365243818044) (lf 77978150488493595035746308)) (node (lf 1008894837821505688) (lf 6862972514117985091624) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 1062971569863491678) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 11811553294) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 94568470126730) (lf 3375481) (lf 94568470126730) (lf 94568470126730)) (node (lf 33538393350181) (lf 9298194935630231552044) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 8707583853505326350344) (lf 876635) (lf 876635)) (node (lf 140753462198448) (lf 9932832788) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1253401) (lf 963864887586111532) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 8265105231896812109908) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 6493920523659648335884) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599019) (lf 9445723842328297963546) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 7822194189957278826520) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 135801497583630) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 8191246158425383026700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358772929) (lf 8781442902787499622436) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 9445804944504986124382) (lf 2483134469)) (node (lf 125905424130211) (lf 7896107275837910876200) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744801) (lf 8707493781512778776584) (lf 141300197744801) (lf 141300197744801)) (node (lf 1621361843262521384) (lf 103359999082510) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (node (lf 103915460010125) (lf 8486529190285791756334) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1062930883168370708) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349897) (lf 864793392365174842) (lf 101715631349897) (lf 101715631349897)) (node (lf 516153) (lf 806221308240166920) (lf 516153) (lf 516153)) (node (lf 103971162662587912732344344) (lf 8117261023746805940236) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 114852675792889672658419772) (lf 103364830920736) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615890572) (lf 8265096191712208519192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 140749501890574) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051161) (lf 8781713105571002810380) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 129754184122416) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 9371954888128416448552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576581) (lf 1152996279987585032) (lf 15369576581) (lf 15369576581)) (node (lf 13429788191944845393964) (lf 1071977664975962126) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 86321931657363) (lf 711654512359882780) (lf 86321931657363) (lf 86321931657363)) (node (lf 104465417232550) (lf 7896107289032050409536) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430150867) (lf 8707754990291166740488) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 6936714446720102334490) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286173) (lf 1026937272601968724) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 1071955126732570632) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 6493992581253686394892) (lf 16846119067) (lf 16846119067)) (node (lf 2089087) (lf 8191201133424225517600) (lf 2089087) (lf 2089087))) (node (node (lf 999887088878043286) (lf 7084324429206577840156) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139101174472885) (lf 135800424169504) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 720660604922314766) (lf 17248821471) (lf 17248821471)) (node (lf 3195157) (lf 15838576728) (lf 3195157) (lf 3195157)))) (node (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2751766537) (lf 7084387488397454164012) (lf 2751766537) (lf 2751766537)) (node (lf 1035941177416278150) (lf 6936669400828223897608) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943847) (lf 9445426601454356086804) (lf 16040943847) (lf 16040943847))) (node (node (lf 7822230220957683957892) (lf 900806796221415454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 8486466154184659615816) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 666609712007069708) (lf 1761367) (lf 1761367)) (node (lf 8121131097) (lf 8781442897289941483546) (lf 8121131097) (lf 8121131097))) (node (node (lf 51131384602653) (lf 1135043453861691459) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 135799081992204) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 140746884644876) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841345) (lf 9445732852826087604256) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 53330676293661) (lf 9150620974244193681436) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 12617932860) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 891800691847462926) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8117459201921619902512) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8781650087062056714310) (lf 1335429)) (node (lf 11208532131) (lf 8486285992607378423848) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 630578715562180616) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040457) (lf 14764703758) (lf 6913040457) (lf 6913040457))) (node (node (lf 2214715405) (lf 3506553) (lf 2214715405) (lf 2214715405)) (node (lf 59927477755949) (lf 9372080991117006307372) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695883) (lf 6936714436824497684488) (lf 1695883) (lf 1695883)) (node (lf 2023669) (lf 140747421515796) (lf 2023669) (lf 2023669))) (node (node (lf 48929945329673) (lf 1135001673426501676) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568025198314593337380) (lf 9150593984532266614870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106505241) (lf 8117234002149041668108) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114816731) (lf 8781713113267584204826) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914654638221) (lf 8412526029114077249560) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 108863664209934) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 990868890010189836) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249018081) (lf 8781496945983028166692) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 9150485872852442087464) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728417) (lf 693629111150690312) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255283307) (lf 990900775847247886) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403111059) (lf 702645114081869848) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580074636) (lf 7084387492795500675124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1827023) (lf 7305703361494888349704) (lf 1827023) (lf 1827023)) (node (lf 2007157) (lf 8707863083279293595668) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278472) (lf 1135009370007896122) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515699) (lf 74774776758280) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 6051252709085342334988) (lf 1794139) (lf 1794139)) (node (lf 141304224768221) (lf 122056528871456) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165839) (lf 8412724187497681911832) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 1112485875318915098) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690018337) (lf 720657306387382286) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 12617187388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3277151) (lf 13356032135) (lf 13356032135)) (node (lf 11342766243) (lf 9298275998224501112872) (lf 11342766243) (lf 11342766243)) (node (lf 15302459524) (lf 81372987424776) (lf 15302459524) (lf 15302459524)) (node (lf 16980484331) (lf 1153043558988234766) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321931657349) (lf 864776899690758172) (lf 86321931657349) (lf 86321931657349)) (node (lf 1071961176731410598) (lf 9371846814931498893376) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 1062924286098604040) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 108861986488346) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129505521691) (lf 1035945571368353878) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543157) (lf 806232303625043980) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 8191093036038052151308) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457101795695841518534718) (lf 8707755003485306273824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1318945) (lf 7379508363183486566428) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 1062947929088426016) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101304993) (lf 846761396367736846) (lf 15101304993) (lf 15101304993)) (node (lf 3326229) (lf 129757136912476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 97318121824393) (lf 9371810775139363586092) (lf 97318121824393) (lf 97318121824393)) (node (lf 5973286983) (lf 8191047997842755108872) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 720657310145576980) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 1116979578335592478) (lf 5838675991) (lf 5838675991)) (node (lf 12953460911) (lf 9150593976835685220424) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 9395355660) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 8781496940485470027802) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 7379400274593406222360) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 1062947927746248716) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329564) (lf 8117360102938608271372) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889590881) (lf 103365099356196) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6510092321) (lf 7084387480700872769566) (lf 6510092321) (lf 6510092321)) (node (lf 8523341883) (lf 15973376110) (lf 8523341883) (lf 8523341883)) (node (lf 15906676901) (lf 1062937480237678606) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 990888681219489840) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 8707854091473201627184) (lf 548869)) (node (lf 123705863954585) (lf 9371846796239801221150) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 1112510066856788028) (lf 12953575599) (lf 12953575599)) (node (lf 6913024071) (lf 846766893925957646) (lf 6913024071) (lf 6913024071))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 6789194545579406164104) (lf 9371846803936382615596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 87970057289736) (lf 13490512009) (lf 13490512009)) (node (lf 2105583) (lf 6493992585651732906004) (lf 2105583) (lf 2105583))) (node (node (lf 14429659287) (lf 1008898684836642856) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 9371972920119112007752) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951382) (lf 999876089398542348) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477880) (lf 9445624763136495632410) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88521223397517) (lf 7084261376612771282968) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665754) (lf 98416625664014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 7305757406889440149516) (lf 69825498701915) (lf 69825498701915)) (node (lf 14167680481138641207360) (lf 129753378816036) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1071977664975962200) (lf 1335435)) (node (lf 55528357437477) (lf 9297969753449839362088) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 76974940848136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121000009) (lf 891809487940616206) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214699017) (lf 3391869) (lf 2214699017) (lf 2214699017)) (node (lf 59927477723149) (lf 8486367060699206123566) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315628109) (lf 8781388844198808289288) (lf 7315628109) (lf 7315628109)) (node (lf 2056439) (lf 8781442893991406600212) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 1135002772938129454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 9298194964217533874272) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972287513) (lf 5903651734897633214476) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072701) (lf 7305649331493499338784) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 7896107267041817853976) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 122057803939854) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 8191345237617185357836) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3318163) (lf 8707863092075386617892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 9150539916047970631720) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 846751500762988552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846282987) (lf 120952453791758) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 900803497686532120) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488437388) (lf 9150593965840568942644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695945) (lf 8781442887394336833544) (lf 1695945) (lf 1695945)) (node (lf 8389566565) (lf 6493974574551758274586) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421711769747) (lf 1144019867797536832) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 792708304630841352) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 720652912099065868) (lf 14832853203) (lf 14832853203)) (node (lf 139104664395965) (lf 7305703374689027883040) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521357615255) (lf 9372062965723380514840) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665309) (lf 12013797408) (lf 103916399665309) (lf 103916399665309)) (node (lf 12986944728738600517664) (lf 891794094777597966) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162383) (lf 13288276038) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4899282953) (lf 3490145) (lf 4899282953) (lf 4899282953)) (node (lf 15503515811) (lf 9150368781461153497132) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 8191020976244990836744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 84672327663636) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 1116978478823964700) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 9371954901322555981888) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 8781641045777941495816) (lf 51133264076821) (lf 51133264076821)) (node (lf 974951) (lf 140747824168986) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 1144037459983581280) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543129) (lf 1112485874379390988) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726917660) (lf 103363488743436) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445881521099734106302) (lf 1062937480238137376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53328528793625) (lf 9150485866255372320796) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 12013830180) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 1062934181702746126) (lf 15772459235) (lf 15772459235)) (node (lf 3162395) (lf 130857722298476) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3506485) (lf 8781713125362212110384) (lf 286739)) (node (lf 123708011454621) (lf 8264916056523206393896) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 135804584968280) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 1062939679260966926) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907278172292) (lf 3391859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 828759099802173576) (lf 8486511174787770613804) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745549) (lf 720650713075810312) (lf 745549) (lf 745549)) (node (lf 17248919729) (lf 96766955749396) (lf 17248919729) (lf 17248919729))) (node (node (lf 14429708439) (lf 837764098019508268) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 9298276015816687157320) (lf 417811) (lf 417811)) (node (lf 48934106603593) (lf 5903624713299868942348) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615675) (lf 1153006175592841242) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 6641584554839210524696) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 98417296834574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 8781496932788888633356) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067257) (lf 792723700276658212) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 9445804943405474496604) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 9150449844055423057960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 630578720528236552) (lf 106115691421873) (lf 106115691421873)) (node (lf 1621361843396968520) (lf 1062946276330831886) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 1225005489071439884) (lf 3359103) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 103915728511117) (lf 9150485876150976970798) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 108860778528776) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 8781541973183208931348) (lf 2056419) (lf 2056419))) (node (node (lf 88520954912905) (lf 1026919680415924276) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857885867424759956) (lf 9150621013826612281444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769369) (lf 6936669403027247153164) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889492541) (lf 8781388857392947822624) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8117414157133615939732) (lf 9150485864056349065240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 129750358917134) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 8707863078881247084556) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3547567) (lf 11811881008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 8486511172588747358248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 999873890375286792) (lf 581699) (lf 581699)) (node (lf 13429788191944845590604) (lf 140746079010830) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 83418980840616371656237074) (lf 1035911486507892760) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61027123585039) (lf 9371846811632964010042) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728595) (lf 891787498916200456) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 9445453626350655242266) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539944263818) (lf 1144024265844047944) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564823) (lf 846775145363636232) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 8781370831999322030092) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513899808129212) (lf 8781442900588476366880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122608365609119) (lf 9150341751067296202780) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 1112492472791433248) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321437) (lf 1062930883167813646) (lf 15101321437) (lf 15101321437)) (node (lf 3457297) (lf 140750776959046) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3228009) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 7896017206044386557996) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 6051225685288554807304) (lf 127008023044231) (lf 127008023044231)) (node (lf 13503516619794991923246) (lf 693635712381304852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822122132367603810436) (lf 810734803673841694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 9298276011418640646208) (lf 3288703017) (lf 3288703017)) (node (lf 14832803989) (lf 9445732839631948070920) (lf 14832803989) (lf 14832803989)) (node (lf 2023655) (lf 8117360110635189665818) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521685) (lf 1144039659006836836) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639513) (lf 1112497969007476748) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 122055186694156) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 9445723845626832846880) (lf 2105473) (lf 2105473))) (node (node (lf 2214830105) (lf 9298167905236374257692) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 1071955128611618852) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 10737680398) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 8117414165925346115632) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 990900775847395398) (lf 1106053)) (node (lf 1008911880453079196) (lf 7379481348182792060968) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 1071986465699643500) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 12616957966) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3154370575) (lf 3408249) (lf 3154370575) (lf 3154370575)) (node (lf 26941055082509) (lf 9371981911925203976236) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855844362) (lf 8781370829800298774536) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1007733) (lf 120956211920916) (lf 1007733) (lf 1007733))) (node (node (lf 48929945346069) (lf 1008900883859898412) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466515) (lf 9150548947436481200212) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 6936642381429482881036) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 8707863086577828479002) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 8264916047727113371672) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 103366105989134) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 8707754992490189996044) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249050873) (lf 7305757420083579682852) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 9445804952201567518828) (lf 2483200005)) (node (lf 99517413499043) (lf 8265042157312772997160) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 8781280757807751200776) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 1071960072789655566) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3211649) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884133) (lf 9150611976940543574062) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 129751499767816) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 1071938082557329428) (lf 1859763) (lf 1859763))) (node (node (lf 720660063086346376) (lf 1008908580441292858) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 466967) (lf 1112466082901360648) (lf 466967) (lf 466967)) (node (lf 103972048106303450790821912) (lf 8191048000041778364428) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 114852675792889672658288700) (lf 108862389141536) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 9150539907251877609496) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 140754065293326) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329693) (lf 9445795892225754628108) (lf 70925010329693) (lf 70925010329693)) (node (lf 3293449) (lf 130853695766576) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3162463) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 8486529186987256873000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369674885) (lf 5682263782215928414216) (lf 15369674885) (lf 15369674885)) (node (lf 110016824868412175078228012) (lf 1153042459476590606) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108257235091) (lf 774704907143184412) (lf 117108257235091) (lf 117108257235091)) (node (lf 1071961176731410598) (lf 8265042170506912530496) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 9445624753240890982408) (lf 14698586323) (lf 14698586323)) (node (lf 16980549861) (lf 8781388854094412939290) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236565) (lf 1117009265149542484) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023575) (lf 1153019920025387016) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 6936714439023520940044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023726687) (lf 8781496943784004911136) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999903581619609754) (lf 7084333436405832597532) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557073053) (lf 1112510064977739808) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321377) (lf 738675003700232206) (lf 15101321377) (lf 15101321377)) (node (lf 3227925) (lf 15972810840) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670217) (lf 9297996777246626889772) (lf 3288670217) (lf 3288670217)) (node (lf 1035945575462789254) (lf 7305604282303086018568) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17114718443) (lf 6493974571253223391252) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957885309060) (lf 963857191004717086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 9150548940839411433544) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721043) (lf 693631310173945868) (lf 52232775721043) (lf 52232775721043)) (node (lf 8658034777) (lf 9445525683944693301274) (lf 8658034777) (lf 8658034777))) (node (node (lf 33537050976269) (lf 1144050654123114616) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622837) (lf 990890333708189708) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 6936768482219049484300) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023808609) (lf 9445795903220870905888) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4362346521) (lf 9372062967922403770396) (lf 4362346521) (lf 4362346521)) (node (lf 8523358271) (lf 13289021510) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 87966836064270) (lf 15906676963) (lf 15906676963)) (node (lf 3408159) (lf 8191246178216592326704) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 9445732873716808532038) (lf 1138823)) (node (lf 15235063971) (lf 9150368779262130241576) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567457) (lf 5460866824533992112136) (lf 70922862567457) (lf 70922862567457)) (node (lf 6913040425) (lf 14898937870) (lf 6913040425) (lf 6913040425))) (node (node (lf 3288457229) (lf 3539321) (lf 3288457229) (lf 3288457229)) (node (lf 59926672416781) (lf 7084360467899201519662) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 7305649318299359805448) (lf 1925339) (lf 1925339)) (node (lf 2056437) (lf 7305703368091958116372) (lf 2056437) (lf 2056437))) (node (node (lf 48930482233353) (lf 1144008872681259052) (lf 48930482233353) (lf 48930482233353)) (node (lf 93091568025198314593337364) (lf 9150621006130030886998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882073) (lf 8191020978444014092300) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114816699) (lf 9445795899922336022554) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682637) (lf 8486313005409049673752) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504365) (lf 135802974158862) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 999876089399148556) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249018049) (lf 8117459195324550135844) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122437) (lf 3293515) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 9298059825442386935848) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 720650709317566472) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040960235) (lf 999907975236206606) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 711652313336627224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062952877965025444) (lf 8264979113515059462196) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1958095) (lf 792708307113869320) (lf 1958095) (lf 1958095)) (node (lf 8389599349) (lf 8781650059574266019860) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635262088) (lf 1008911878976176192) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564857) (lf 806232303356608520) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 87970325725196) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 129753110380576) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52231030448159) (lf 8486511163792654336024) (lf 52231030448159) (lf 52231030448159)) (node (lf 106115557187757) (lf 891811142845382682) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313305) (lf 738671705165299726) (lf 70925010313305) (lf 70925010313305)) (node (lf 3244301) (lf 120958896275516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 891803995751907463) (lf 3318163) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11745435815) (lf 9372080988917983051816) (lf 11745435815) (lf 11745435815)) (node (lf 125358554284164) (lf 6493920521460625080328) (lf 125358554284164) (lf 125358554284164)) (node (lf 16980484325) (lf 1071986461069115406) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516339658901) (lf 900805696709787676) (lf 99516339658901) (lf 99516339658901)) (node (lf 130854635823270) (lf 8265105220901695832128) (lf 130854635823270) (lf 130854635823270)) (node (lf 981902380739747986) (lf 1071931485487562760) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443547829) (lf 10335485978) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944730714125) (lf 1144031962425442390) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639465) (lf 1112477078286237708) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 8707601870102859120652) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358985951) (lf 8781541979780278698016) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2214846493) (lf 7084387479601361141788) (lf 2214846493) (lf 2214846493)) (node (lf 139100905971885) (lf 1112518861070893088) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345474209) (lf 891797393312530446) (lf 141302345474209) (lf 141302345474209)) (node (lf 3375385) (lf 140752253354076) (lf 3375385) (lf 3375385)))) (node (node (node (lf 106507) (lf 3342701) (lf 106507) (lf 106507)) (node (lf 101716705222821) (lf 7896107278036934131756) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166964745) (lf 8707556831907562078216) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718415) (lf 8117288049742616723476) (lf 17114718415) (lf 17114718415))) (node (node (lf 5838725143) (lf 1134993976845107230) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 9298167929425630068808) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 792710503452491788) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754200477940) (lf 8117459189826991996954) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85835946946058649289785356) (lf 7895909108658213191704) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12416524441) (lf 1112518859728715788) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520860) (lf 8191147079233580695564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889590849) (lf 108862657576996) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357631641) (lf 9298023791147809767454) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228243487) (lf 17181335680) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1071944679626637326) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 999895880608448560) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 8781641067768174051376) (lf 155655)) (node (lf 123708011454623) (lf 8265105202209998159902) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 1071960077420576828) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 891802890870751246) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 828759099802173604) (lf 8265096202707324796972) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512009) (lf 6493974564656153624584) (lf 13490512009) (lf 13490512009)) (node (lf 17248936113) (lf 6936714443421567451156) (lf 17248936113) (lf 17248936113))) (node (node (lf 10671546515) (lf 1026913083346157608) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 9150620998433449492552) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 1062926485121253388) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 990876586591584282) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638235) (lf 7379409281792660979736) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 135800021008398) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 846753701665669132) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002361) (lf 140748495257636) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1153042459476590680) (lf 1335443)) (node (lf 55528894308389) (lf 9150422822457658785832) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288176160) (lf 6493884492663606050824) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8120999977) (lf 96762929217550) (lf 8120999977) (lf 8120999977))) (node (node (lf 3288440841) (lf 3416479) (lf 3288440841) (lf 3288440841)) (node (lf 11068316686594672459788) (lf 9298023799943902789678) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6241755149) (lf 9445471630853560107016) (lf 6241755149) (lf 6241755149)) (node (lf 2023651) (lf 8117414150532183326740) (lf 2023651) (lf 2023651))) (node (node (lf 84628054252200188107194376) (lf 1135002771931029550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 134702859460757) (lf 9298276029010826690656) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426865689) (lf 6051225687487578062860) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889607261) (lf 8117306070738196004896) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 121508719730829) (lf 8265042148516679974936) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 135804584968206) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265145767599913156766) (lf 8707854071681992327180) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326211) (lf 9445732855025110859812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3293529) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 8265105207707556298792) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595480224) (lf 891787497707782152) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1126030764565946594) (lf 122052099637262) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801187861) (lf 954846693215076376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 9298167918430513791028) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 7305757404690416893960) (lf 1843407) (lf 1843407)) (node (lf 8389566549) (lf 6936696432321592819738) (lf 8389566549) (lf 8389566549))) (node (node (lf 102815008792731) (lf 1026930675532202056) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 806241099449761800) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 8117288045344570212364) (lf 16846135515) (lf 16846135515)) (node (lf 139104127525053) (lf 792721501253402656) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014166282395) (lf 7379454319987958022172) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021045) (lf 806241101060374560) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450695200) (lf 81369766199310) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211535) (lf 120959567364166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503581351) (lf 9297942734051098345516) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 8707529810309797806088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 6493947549655459119124) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136348821) (lf 1134992877333479452) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719401) (lf 9298185939426093072448) (lf 3288719401) (lf 3288719401)) (node (lf 14832804051) (lf 9445723832432693313544) (lf 14832804051) (lf 14832804051)) (node (lf 974935) (lf 6936768489915630878746) (lf 974935) (lf 974935))) (node (node (lf 51131384569883) (lf 1035953267949748324) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120705081) (lf 846775145632071692) (lf 8120705081) (lf 8120705081)) (node (lf 105181121517887267174711324) (lf 108861046964236) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445881521099733975230) (lf 1071944679627096096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362346527) (lf 9371846795140289593372) (lf 4362346527) (lf 4362346527)) (node (lf 9298023808194401697948) (lf 846775147242684452) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 1071941381091704846) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 140753327095916) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 8117459208518689669180) (lf 548883)) (node (lf 123708011454617) (lf 8412490009113151242280) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 129754385449048) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 1071946878649925646) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 85771370446980) (lf 3424627) (lf 85771370446980) (lf 85771370446980)) (node (lf 828759099802157192) (lf 9150593961442522431532) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 876621) (lf 8117288043145546956808) (lf 876621) (lf 876621)) (node (lf 1941681) (lf 103364025614356) (lf 1941681) (lf 1941681))) (node (node (lf 14429642887) (lf 864785695783780396) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 9372062992111659581512) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 6051198665889813790732) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523833403) (lf 8191345245313766752282) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230805) (lf 7379454317788934766616) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126003273486450842) (lf 1466382) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 891789697939456012) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249067233) (lf 8191147092427720228900) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 8781713150650979549278) (lf 2483101701)) (node (lf 88255274414894044227608580) (lf 9298023796645367906344) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421857) (lf 8117197971152999383048) (lf 106115691421857) (lf 106115691421857)) (node (lf 1621351947657871400) (lf 1071953475719790606) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1225005489071423496) (lf 3383707) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 130304812916909) (lf 9371846805035894243374) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731143) (lf 9127526408) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 9445624759837960749076) (lf 2056403) (lf 2056403))) (node (node (lf 101715631349909) (lf 1116991672963498036) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002839869819446395028) (lf 9298276032309361573990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426767385) (lf 7305604284502109274124) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889361469) (lf 9445471644047699640352) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8117414157133615939724) (lf 9371846792941266337816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 135805524606990) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371950412022486253726) (lf 8781650055176219508748) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3383707) (lf 120958090969136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 9150593959243499175976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369674953) (lf 1062924286097997832) (lf 15369674953) (lf 15369674953)) (node (lf 13429788191944845590572) (lf 999920069864292366) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371454885892) (lf 1116976279800709144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11142112670088899641358) (lf 9298167921729048674362) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5839167571) (lf 8117459179931387346952) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 90170288537626) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 1144024264971190339) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023615) (lf 98415418212360) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 9445453618654073847820) (lf 14967070875) (lf 14967070875)) (node (lf 9335178535360133824700) (lf 7305757417884556427296) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122608365592731) (lf 6641602571436743295004) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138605) (lf 891811143248035872) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 1071938082556772366) (lf 141302345490653) (lf 141302345490653)) (node (lf 3522833) (lf 14764703832) (lf 3522833) (lf 3522833)))) (node (node (node (lf 756688309476966532) (lf 3309929) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786647049) (lf 8486313016404165951532) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575865450695) (lf 84671522357256) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13503584176538449985582) (lf 8117261028144852451348) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822230220957885309074) (lf 837756401438113822) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362477613) (lf 9371900862525073948744) (lf 4362477613) (lf 4362477613)) (node (lf 16443416725) (lf 9445795890026731372552) (lf 16443416725) (lf 16443416725)) (node (lf 2023639) (lf 8191147086930162090010) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477261) (lf 1117019160754192486) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 76971719942156) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 129751768203276) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841401) (lf 8707863089876363362336) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 35736342732825) (lf 8486529180390187106332) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 12013928496) (lf 4362592315) (lf 4362592315)) (node (lf 7315693667) (lf 792721498568917006) (lf 7315693667) (lf 7315693667)) (node (lf 3391773) (lf 8707709976285125509168) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1062958370959065158) (lf 1138821)) (node (lf 1008911880453079192) (lf 8264925063722461151272) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 1112519965682810988) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 13288128526) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044522893318) (lf 3424633) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 9298276000423524368428) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 9445453616455050592264) (lf 1794255) (lf 1794255)) (node (lf 958515) (lf 122055723565076) (lf 958515) (lf 958515))) (node (node (lf 18143619751945) (lf 1026915282369413164) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 9150593983432754987092) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 7305577262904345001996) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 8781650062872800903194) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 9150359763266782461976) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026797) (lf 135802302988302) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424395685918) (lf 8781541968785162420236) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249050849) (lf 8117414159328276348964) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 8412616109902717845544) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171361) (lf 9445363544462503018504) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449976939) (lf 1153024867290284046) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3309953) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 9150620984139798331438) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 130851011411976) (lf 7449731087) (lf 7449731087)) (node (lf 1728691) (lf 8781641052375011262484) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278484) (lf 1026922978950807610) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516119) (lf 74770213355528) (lf 516119) (lf 516119)) (node (lf 103972048137830297584074776) (lf 8707556834106585333772) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 114852675792889672121417788) (lf 10738139168) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18144022454287) (lf 8265105198911463276568) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 846775146168942612) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051105) (lf 9445804899425009385484) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326217) (lf 140749300564016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3211615) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 9150611973642008690728) (lf 1368103) (lf 1368103)) (node (lf 15302557896) (lf 5903624711100845686792) (lf 15302557896) (lf 15302557896)) (node (lf 13429788191944442740780) (lf 1062971565098647566) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117108525670547) (lf 783712106397941788) (lf 117108525670547) (lf 117108525670547)) (node (lf 130853696299174) (lf 9150485886046581620800) (lf 130853696299174) (lf 130853696299174)) (node (lf 14295916691) (lf 990866690986934280) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 96767358402586) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888236557) (lf 1008923973604081750) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 98415686041612) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 7305649320498383061004) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 891800693055733792) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999903581619609750) (lf 6862999529118679597084) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139101174472877) (lf 999897534305124384) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490593) (lf 10334978062) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277077) (lf 17180917848) (lf 3277077) (lf 3277077)))) (node (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 89462576903014139050622984) (lf 9150449846254446313516) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1035945575865442438) (lf 693629115311538184) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943791) (lf 6936696429023057936404) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 1008893187278503966) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 9371909869724328706120) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232775721031) (lf 720652908340822028) (lf 52232775721031) (lf 52232775721031)) (node (lf 8658034745) (lf 7305757414586021543962) (lf 8658034745) (lf 8658034745))) (node (node (lf 51129237020685) (lf 1144050653250650179) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526441) (lf 1112510063635562508) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 7305703363693911605260) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023808577) (lf 9445804910420125663264) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6509830169) (lf 9297933719155262193694) (lf 6509830169) (lf 6509830169)) (node (lf 4228341807) (lf 15839158380) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 990879885126008846) (lf 15369789605) (lf 15369789605)) (node (lf 3440927) (lf 8707755012281399296048) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 8781713137456840015942) (lf 1204359)) (node (lf 1017911383462019235) (lf 9371729708147047514152) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862469153) (lf 5682227753418909384712) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121016393) (lf 15838576654) (lf 8121016393) (lf 8121016393))) (node (node (lf 2214715401) (lf 3187075) (lf 2214715401) (lf 2214715401)) (node (lf 33538124849165) (lf 8486313017503677579310) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794187) (lf 738665111585325064) (lf 1794187) (lf 1794187)) (node (lf 2007267) (lf 792714904183635988) (lf 2007267) (lf 2007267))) (node (node (lf 84626873552489231146975240) (lf 1008901983371526190) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93091568025196665124454420) (lf 9372081014206750490710) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332425) (lf 8707529812508821061644) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250171) (lf 9445804907121590779930) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 9297996766251510611992) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504349) (lf 12013207566) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 1062926485121859596) (lf 140202833862815) (lf 140202833862815)) (node (lf 141303956119745) (lf 8781541981979301953572) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 9371846801737359360040) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197695649) (lf 738665108095483912) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726115) (lf 1062958370958917646) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220629) (lf 756688309610414104) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 8265006135112823734324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 8117360100739585015816) (lf 14966972615) (lf 14966972615)) (node (lf 8121131109) (lf 9445732846229017837588) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 1026926277485690944) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 1112477078017802248) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 6493974566855176880140) (lf 6241869851) (lf 6241869851)) (node (lf 141304224653501) (lf 130852622024736) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52228882915343) (lf 9150593950447406153752) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 990890334647713818) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555800609) (lf 9932275726) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260685) (lf 122058407919676) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 7379481350381815316524) (lf 11342766215) (lf 11342766215)) (node (lf 15302557828) (lf 6936642379230459625480) (lf 15302557828) (lf 15302557828)) (node (lf 15906676909) (lf 1153051255569743886) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525703317) (lf 963856091493089308) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 9150548936441364922432) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1152996279988191240) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 120956614574106) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025429) (lf 1026943869671735392) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825639449) (lf 12013633548) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726983244) (lf 8781388846397831544844) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 140204578824415) (lf 9445624766435030515744) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 35736342749213) (lf 7896107269240841109532) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 1071955128343183392) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821409) (lf 84668301131790) (lf 17248821409) (lf 17248821409)) (node (lf 3408153) (lf 129757271130206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 122891) (lf 3162479) (lf 122891) (lf 122891)) (node (lf 97318121808009) (lf 8265042159511796252716) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528713) (lf 8781343808202534502408) (lf 4899528713) (lf 4899528713)) (node (lf 17114718383) (lf 8191075026037589147668) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893331) (lf 1144001176099864606) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 9371954905720602493000) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 891789696731037708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 8191246166121964421146) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736280084) (lf 8264843990133075312664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622825) (lf 1071955127001006092) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 8707655913298387664908) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889394241) (lf 11006574628) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 106113677910173) (lf 7896107270340352737310) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 1112492473865175088) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 1153009474127265806) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326245) (lf 1062946276331159600) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548871) (lf 3391797) (lf 8707863098672456384560) (lf 548871)) (node (lf 106113677893785) (lf 9150593953745941037086) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 108863664357446) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 90165859352590) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020136461) (lf 3482023) (lf 3020136461) (lf 3020136461)) (node (lf 792726454291169416) (lf 9150539918246993887276) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646729) (lf 6936696422425988169736) (lf 1646729) (lf 1646729)) (node (lf 1958065) (lf 7305649324896429572116) (lf 1958065) (lf 1958065))) (node (node (lf 14429642899) (lf 783720902490964012) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 9298194951023394340936) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 1152998479010840588) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523849851) (lf 999883785980543002) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682651) (lf 8264852997332330070040) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 98417028366350) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 8117414146134136815628) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002337) (lf 6936768495413189017636) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 729663413244969092) (lf 3162439) (lf 1071986461069115480) (lf 729663413244969092)) (node (lf 55528894341157) (lf 9297996775047603634216) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268019740704) (lf 6936606350433440595976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778593321) (lf 990888681219162126) (lf 6778593321) (lf 6778593321))) (node (node (lf 3288604685) (lf 3441021) (lf 3288604685) (lf 3288604685)) (node (lf 103915728511141) (lf 8412616113201252728878) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315496973) (lf 96766150443016) (lf 7315496973) (lf 7315496973)) (node (lf 2023635) (lf 8117459186528457113620) (lf 2023635) (lf 2023635))) (node (node (lf 84122774184073) (lf 1144009972192886830) (lf 84122774184073) (lf 84122774184073)) (node (lf 6936804533563976614036) (lf 9372063005305799114848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 84671790792716) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926889558109) (lf 8191093047033168429088) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6936696433977169445004) (lf 8412616101106624823320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977645) (lf 129749620252686) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194654) (lf 8781641047976964751372) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3416479) (lf 103365904662576) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1351813) (lf 3178845) (lf 1351813) (lf 1351813)) (node (lf 125906229436549) (lf 9150548923247225389096) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 74772696383496) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 129749620555790) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 1008889888743620632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026184060943) (lf 8265006138411358617658) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843401) (lf 846751502642413576) (lf 1843401) (lf 1843401)) (node (lf 8389566517) (lf 720660608680460314) (lf 8389566517) (lf 8389566517))) (node (node (lf 6862900449933387776138) (lf 1035937874786959432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466519) (lf 792708309194244104) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 8191075021639542636556) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345131228) (lf 8117360113933724549152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606352326811) (lf 8412471988117571960860) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399599773) (lf 1112485875721568288) (lf 103916399599773) (lf 103916399599773)) (node (lf 12987084341976450662432) (lf 990873288056143886) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326223) (lf 129755660517446) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503515783) (lf 6862999537914772619308) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 8781316786604770230280) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 6936669407425293664276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283269) (lf 1144000076588236828) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362477615) (lf 9150620994035402981440) (lf 4362477615) (lf 4362477615)) (node (lf 14295916693) (lf 8707863076682223829000) (lf 14295916693) (lf 14295916693)) (node (lf 2040055) (lf 7305703371390492999706) (lf 2040055) (lf 2040055))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825541145) (lf 1112492471449255948) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715324264476) (lf 9395961868) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 9445881518900173848766) (lf 1153009474127724576) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6509830175) (lf 9150548916650155622428) (lf 6509830175) (lf 6509830175)) (node (lf 9298023808194401632412) (lf 98417297260580) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504007331) (lf 1153006175592333326) (lf 15504007331) (lf 15504007331)) (node (lf 3244315) (lf 140753461313646) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3359031) (lf 8781541995173441486908) (lf 548899)) (node (lf 864779649745649816) (lf 6641611585233067819048) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 130853897093208) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 1153011673150554126) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 94567463469188) (lf 3252619) (lf 94567463469188) (lf 94567463469188)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 8191075019440519381000) (lf 876611) (lf 876611)) (node (lf 2105521) (lf 108861583835156) (lf 2105521) (lf 2105521))) (node (node (lf 7895918115861830975622) (lf 954857688331354156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 9372081006510169096264) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 81373255860236) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114833147) (lf 8781641055673546145818) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386186381) (lf 8264898033328603856920) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 98418102239246) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 8117459182130410602508) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17249067201) (lf 8707655926492527198244) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 9445795937305731367006) (lf 1409392645)) (node (lf 99517145063587) (lf 9371810772940340330536) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691323553) (lf 8190984947447971807240) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361843396739112) (lf 891816085010481166) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 9150593962542034059310) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 120955406614536) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 990873288056700948) (lf 2056371) (lf 2056371))) (node (node (lf 101715094446217) (lf 1135006071473012788) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 9372081032898448162936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584173128) (lf 693631314334793740) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68726792364093) (lf 96767761055776) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414155484147122316) (lf 7896161310237346398232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 130853897093134) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 9445732841830971326476) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 122057602613296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 9298167911833444024360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295834757) (lf 1071931485486956552) (lf 14295834757) (lf 14295834757)) (node (lf 13429720636300764741676) (lf 1062970465587003406) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83418980840616371656237060) (lf 1134990678310223896) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221927) (lf 9298276008120105762874) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 8191246156226359771144) (lf 6107619411) (lf 6107619411)) (node (lf 16712114389) (lf 6493992588950267789338) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539877081226) (lf 1008922874092453972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1368215) (lf 1062947927477813256) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 90169349013516) (lf 14698569883) (lf 14698569883)) (node (lf 9445872510601273245884) (lf 8117414157129253093408) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 855771900802187414) (lf 6862963500321660567580) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557138589) (lf 98417028825120) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025212065) (lf 1153002877057400846) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178773) (lf 14898937944) (lf 3178773) (lf 3178773)))) (node (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288670245) (lf 9297969755648862617644) (lf 3288670245) (lf 3288670245)) (node (lf 963883583378350214) (lf 6493947543058389352456) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13503584176538181550126) (lf 8781343814799604269076) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7822230218758660702340) (lf 864777999202385950) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362477609) (lf 8265105225299742343240) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364884) (lf 9445804897225986129928) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2039929) (lf 8707655920994969059354) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 1135043454868357240) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 98415686647820) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 130851279847436) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841377) (lf 8781650066171335786528) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4362346525) (lf 9150611967044938924060) (lf 4362346525) (lf 4362346525)) (node (lf 4362592303) (lf 16577331248) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 846764694902669326) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 891809489148756016) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8781641079862801956934) (lf 1204357)) (node (lf 1008911880453062808) (lf 8412499016312405999656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 1153052358504087662) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121016421) (lf 720910) (lf 8121016421) (lf 8121016421))) (node (node (lf 1006739465) (lf 3449251) (lf 1006739465) (lf 1006739465)) (node (lf 33538393350157) (lf 9372062976718496792620) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 90169080578056) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 130851816718356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48930482233365) (lf 1116987274916986924) (lf 48930482233365) (lf 48930482233365)) (node (lf 33538661720085) (lf 8486511197877514797142) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 666609716570521612) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114816747) (lf 9445732849527552720922) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682645) (lf 7379508360984463310872) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 108856349188110) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195679) (lf 9445624755439914237964) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249050817) (lf 8707709969688055742500) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 8486403086197690269736) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557105825) (lf 666607512983814152) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742819) (lf 108857557303310) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161191059) (lf 109960491499587) (lf 14161191059) (lf 14161191059)) (node (lf 130304812884109) (lf 9298194936729743179822) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695943) (lf 140746616209416) (lf 1695943) (lf 1695943)) (node (lf 9224480056518695862450) (lf 9445723839029763080212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828746454143238280) (lf 1116994971498381370) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123072213014) (lf 98415417606152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 103972048137830297449857048) (lf 9445426597056309575692) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 114852675792886373586534460) (lf 120957017227296) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52229017165851) (lf 9150548914451132366872) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1112492471986126868) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329689) (lf 693635708220506126) (lf 70925010329689) (lf 70925010329689)) (node (lf 3178765) (lf 108864268189756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3244383) (lf 13355901063) (lf 13355901063)) (node (lf 3154452519) (lf 9150620980841263448104) (lf 3154452519) (lf 3154452519)) (node (lf 14228717700) (lf 6051198663690790535176) (lf 14228717700) (lf 14228717700)) (node (lf 15906726117) (lf 1071978764487606286) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136283283) (lf 837755301926486044) (lf 117110136283283) (lf 117110136283283)) (node (lf 130854635831471) (lf 9298059838636526469184) (lf 130854635831471) (lf 130854635831471)) (node (lf 14698602707) (lf 999873890375893000) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 103364428267546) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477275) (lf 1026938372113596502) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 135799081385996) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 738667310608580620) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711704186634616894) (lf 8117459193125526880288) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581552459926) (lf 7084360458003596869660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472861) (lf 1112511164489383968) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 792718200033984526) (lf 17248821469) (lf 17248821469)) (node (lf 3293461) (lf 122060555403356) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900812294652502148) (lf 3260781) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92919941079177) (lf 9298023798844391161900) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 8117261021547782684680) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 7305631310497920057364) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080579607) (lf 1026907585788018718) (lf 2080579607) (lf 2080579607)) (node (lf 11879702697) (lf 8486511190180933402696) (lf 11879702697) (lf 11879702697)) (node (lf 52232775720983) (lf 738667307118739468) (lf 52232775720983) (lf 52232775720983)) (node (lf 8120901689) (lf 8117414153830718210074) (lf 8120901689) (lf 8120901689))) (node (node (lf 51131384569877) (lf 1144052853146370172) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526425) (lf 1112511163147206668) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520916) (lf 792710506137124876) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023611969) (lf 96768029491236) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53330676293657) (lf 7084360459103108497438) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 15972810803) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 999887084514967566) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 8781541988576371720240) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 999920069864292440) (lf 1335431)) (node (lf 1351717) (lf 6862999535715749363752) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 5903588682303826657288) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121016361) (lf 15972810766) (lf 8121016361) (lf 8121016361))) (node (node (lf 3288457225) (lf 3219847) (lf 3288457225) (lf 3288457225)) (node (lf 59927477723173) (lf 7084387489496965791790) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925259) (lf 8191093033839028895752) (lf 1925259) (lf 1925259)) (node (lf 2007251) (lf 8117360107336654782484) (lf 2007251) (lf 2007251))) (node (node (lf 84628054144109948558278664) (lf 1026916381881040942) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916265447589) (lf 9298185957018279116896) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 8781316788803793485836) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 90170691190816) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 7379562404179991855128) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860085) (lf 16576610318) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 1071933684510818316) (lf 140202699612319) (lf 140202699612319)) (node (lf 17248821441) (lf 9445624768634053771300) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 7896161319033439420456) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197630113) (lf 9126920200) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846266603) (lf 1071965570347876366) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 774702708119928856) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062952877965025420) (lf 8486403092794760036404) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040714439) (lf 8191147077034557440008) (lf 16040714439) (lf 16040714439)) (node (lf 8121131093) (lf 9445804903823055896596) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 1116998270033264704) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 806234502379896840) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 6936696424625011425292) (lf 6376087579) (lf 6376087579)) (node (lf 141304224522429) (lf 140748226822176) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86440483642843358226989070) (lf 9298185917435860516888) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139101174472891) (lf 1112510064575086618) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313249) (lf 792714901499052046) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293453) (lf 129754989428796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751668233) (lf 3375457) (lf 2751668233) (lf 2751668233)) (node (lf 15503532199) (lf 8264925065921484406828) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 7305577260705321746440) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 1153052355081388046) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516071190661) (lf 1008892087766876188) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622125) (lf 9150593972437638709312) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076883) (lf 8191345235418162102280) (lf 51133264076883) (lf 51133264076883)) (node (lf 991351) (lf 129752707727386) (lf 991351) (lf 991351))) (node (node (lf 51129237069845) (lf 1117015862219309152) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639541) (lf 16577036300) (lf 8120639541) (lf 8120639541)) (node (lf 105180088500219139439820828) (lf 9445471633052583362572) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 140203773386943) (lf 990879885126467616) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846489) (lf 8265042150715703230492) (lf 2214846489) (lf 2214846489)) (node (lf 139100905906333) (lf 1153019921635999776) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564941984) (lf 990876586591076366) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 130856782774366) (lf 3424537) (lf 3424537)))) (node (node (node (lf 221195) (lf 3211631) (lf 221195) (lf 221195)) (node (lf 101716168319113) (lf 8486403088396713525292) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286921) (lf 9445426594857286320136) (lf 5973286921) (lf 5973286921)) (node (lf 17248936173) (lf 8707583860102396117012) (lf 17248936173) (lf 17248936173))) (node (node (lf 10671562903) (lf 774711504212951080) (lf 10671562903) (lf 10671562903)) (node (lf 12953460909) (lf 8486529204579442917448) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631495) (lf 76971719639052) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 8707755000186771390490) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736230924) (lf 9150287705672744402968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16711622809) (lf 1153057303689166860) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232471708) (lf 8781442889593360089100) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926620958785) (lf 120957285662756) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123705863954589) (lf 8265042151815214858270) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341855) (lf 135801497911344) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 11006148622) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 1071953475720118320) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p28744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x321489a9132a21b44bc5e38ded010234f424e8499012e321426484851e8a3d0c88688f5226a44cc8828f490b6213d47a388f30aee13442805135802a006c1bb837500d9443604181d1225244cc882c49d093216a486a85a290e7227c439510381064432828c37f20a1435604184050216073a460c8c11276440c46348c1a1aa441446050d583ee4352899c4070f1e111a4d9c023002a006c24c8103136544c61bf912aa1c7100c871512f8102384404c8d6087070c1c09f8382a25b0c1c1c1512b8dce1c0a894c083224f0cfc19d81cea22f020c88b512587da0fcc476880d11f922ae45688aa927f42fc49f46fd8dce0df437e51238d9e1bea890c53f037a050288fc20b0889447624c9112a237209c43851198e8a15ea88bc405088e0cfc0e75115828241143db5113890e1322888c4d10a09443e29588bea21b103c168834f039d442e41188251151442644b8808a20f030c18d4815915a2052882c1e91175440e0f081f711e9440612d82d106760a1287fc0830102351c69181bd19e943f60418807878a422a17ac40305e91e9e3d388070635222605f888906350bd612d82f505a143ee37386fca1f31b9c82850f78932132287ac6d30cb61d1a867c6e706fa4142861c6d32185431e04090c6a0cb0dd420383010885412e86790648fff0cdc82587fea1e71b5c19650db87da107a867d0cf21b543c60bb8d30a1c3237c3bc88e4901b103487047ab8f56203218dc305063543be374870f0ec143a6041808121d230b40af8c1ca1d305d40ad8c76a14f02f40418081214e020c04090e8a1db15c40d450eb8106020410583cf034d39860ed8e60a1d3059c0a9816b1a61439e18683d106da1b5c1954e61810636e473e81bd1cc1439617990cca1c7111c19e82d08b3b020c2ce81d0a1c3020c187871b071d437e04082ff057e0204011801505fe197412782b8a1bb197c3a550db92861dfc4b150d9903e225644b88949d0b3a144b1876d12c13a163bc877312ed24a617c90cc8443237c481828f0046008400a8249125203a41108e84a1af093c16050d583c623ba869c12321a31ea444c432f861a0cba867c7730eea24ea866c67d05a942e6041830f21713a1604180811d0a3b440ad8d52a197017c62e50c9861a0db419550c78cbe0afa860c3972181431632f8748a187196c3a450c1827e3b1285fd0bf12c21dec49d50bf8ef21dfc4a050bb92261de448c41d381fe10140e741d183a20d2c0e950a7a17605d40af8d22a14b104c852492d91c624b404190bf076a0e7485350bf91c624b404180810042005446680e9017e344c733ce6702c63a9285ec7ab104542ee04180811a8a39ec0ad8ec88fbf225c3ef50b988020e1a852c0830216429285bc05f024542d637386d106e61bf2444d0b102411eb63d688890d2d42ce24e819d0af142c685687dc8c23178430850af903a42b64528806a1571c6c3b2480f8f5a203c19b50a984ca19e430947e18fbe225c40f42cf8dd210443b287670d5e0b3c1aa47a98f521f82853c96f211624da852c5a103ad428e38a8746844b089411182211255089648a822512110ca61868328865b0c3419650a18102008c00a824f049a0f6c15f48bd80c222f284fc16318dd3dde0408f771f620a846b0509d92de25cc3b8893ea13702047d88d6121330a8c7d350978e160e061838380a12b1df44b750938e1e1d8a848cc2305af325c1508cb285ab0b541a482d6932b0dec8474991932a147c4c8508f820604da3eac8830fa942362a381488e9f07140e1814d061e0e243518354864f0c34193474b8e9e1a6c3a5508b861e1c541c650898dda040c2688502a10f1b9c3668a42a10b1aac2fe5083861e0e1a840c6e72101290636a874c945f0fbc21383372096206a2f3c6e71481112637582630bce183a09dc69b0d5a13ba099c13b067e04ca222c44906761112515ca2f14521dcc515508186fa1b3c380507f86760d24144507d832e13ac2bc507b83360104046507986f60a2a83bc03f20b5064e0c9886ca0eb0374436c081007a02323d1c7a310d9023e04082b5007e023a839c349088541c601e81a1011941be1bc8702a0db010422c506b8dce419a834c0810082023a833c37d0e0541964b9895f0eee24fa522ca4506961d9a831c63110e6227c43450618552023a523c37b062603f48204a458dd2140c3568760851b097c3094287850e0cf41464a4386fa1c024d9c0ff01fa169424e8026936326c44d989b70a1226f2520c37f0e0128fe51f8a47149a14245214a3f947e29142868a40947f144c28f8a3e936326bc4da850d136126be289851f135d417e13285e10c1d417636686faa0b7020404750598f7a2136441884c8ff7216c3fd505789760b6a82ac54d0941414e3978652a0a31b2c37f504f86f60a12445c8a51115209e44e8826a09b007c00c8070a09722b4407504984fa01c206cc4130e1e03623e1c89d0f85411e0948354a08b22743f147c58fca227c3e2504390f2216c3df47f78f76223c3fb486386660cd4211478790ca218a27ec3ed060e0e541c044cd899a13f206cc6e90b3a1e1c3b240d181a2036401350418dd6097c1aa424184620904013503f86f6040c2829037026e12f402a806b08e140f61bb8207026940ee12f860ea0730d641828227074e0c6281bc1030a052c6e37186e5163540d61ac83930841) (q (ReplayFast.packedGroup 6 0x128283dc6ed222141be32186410d6d2ff6040819b17f9419e2dd855ca083121c7f5c5d909913fa6040907a8ebf1d7c2d44f41807204c413f80769dcb1c541c44a23944e0e4c5114e9f8b66158a742c12b00dd2ff60468091007e0aea5f7c48711d91f0640c87c09093227c4244bb9a19209224bbc6d50e9125ce04180b5211925be0cd808c8b5b1bb437485ac92c31bb437485a292870d14359860e9283067410b47e991061fa249cc055090611c249bc2a7060524ce32889319046213a21ec431087a0d52496c3130622009a490d0430ca123ee391865091df41041aa847108e6096424c84bd004e136428148ed808a13ac22b48eb80e201bc1bd813491af00ec22c4879894e00bc04490430c9d208e42d88788b570dec09c45a78b5612542d3467b892e126c2d246738cf619cc2504809820e140a3c8c6e9081a42aa3b2c6e90ec91c0e18680db06e20caa21ac083070f0c3c1c34221833a065427740f1a25e020400a802102a2088438180f1064203a4096812f1a7a44dc6f640f191ae03c43c8882311f21e6403088d7225e10d40a8849d01022022411c0f111ae10d40a88061225e127404088ed101315ec10989208f2303c446b843500c21bbc411879111de04fc47688091261208e07888d7086a018447d813f11da24e4404c80d0f411e46078876b04420e4489783650852208c41288a9103e225c40486ef11ae1c0c05e843500c21aec18d8791101a1e8447688eb11fa0c8c1e0870711d21cc43238f7691db44bc04088ed1bda24840de85cd1e9123b62ea85db11da058c71381bd200123b60408cfb037a35ea3c8c0f10ed6235c381843504420e440a88061225e02041f383e506460af432387370e6215540b185590e16248467d893311da06f42ea8d7a81e3235c21a80611f6a03c43c8813f0dfe203449889390ef624da37fd09d125a25043b6894281e31c0c1108151002a008437386ff064a1b3c078493f898e1162496c7750ef625da494c4e70d6d235e040843511ae3eb40b18d608e031b9c3804923927e42fc84a895e924334f40b18f4691af054424e857b0b9612740a8857b010617640e84703886a0544897849d01021c0c69e8d1102be111c6bc48cf867e0cec0eb479191de23ec3bd88f88e0710d40a8912f093a058c0ad8e9f088e39ca21ac151225e127404180811d8634a421a8eed0e0639940ba8eeb0edf173c2bd470382a2020c21a8eed010234a46eb912f1d86018404b8c6f0256174c10b44358102020c6948dd7225e3b0c110815100c2005400d80210b0210d477581751cca025c637812b041e03a4036832106460a141a7834903ad10d6041912f1d861274223422182a244bc24e8083086a3b0c2238220886b44bc04084351a7a05847a04435893a05440408435088f17642bd438788160e1a21ac43502ca058c6b944359af205847f54221810602043c840618e063ed4223849d086a233c0308221040e08042bd88b9124624a447c895f11ae1dbc0498973219a2482494c0830ef23a1447a880d219a24cc48e813f0126375a110c061086a1c0c7da8447117208840fe892912be23e43b78973219a249c49049298ef23a1447a90cd123a024c3798e2484431c0c7da843500c222e44678447093a15ec1088405124624a485c844306da0dd486f892d21c642ec3bc8220925f017c6534929810624a47758ee90ab21bcc4af4929802a00840b1815b1ff23a7c37980e9079a021c48b4923a1c2238a46bc0831bae389c71281630b76237a030c8cf086a1c0c223820b0bb20834102806091731b9c8374061802a006c263806f00c2389c04b8cbc80c3005400d806f1f6a020c39488d71bae31040b188b900c2236a46bc08311ae235404b909e91af0b5434080971981233e0408d60886b1c0c7da8447093a020421a88cf12c2235c0fe857b1af216ec6bb48d7810233ec0418d29093a126447d81bd012635ec49189290b51233e0408cfb010634a422385d3040a35ec0de88fa886b235c2238083002a008421a820b041a081447288cf11f6021c48c83bb079a24e449780e9027e02fc732443591ae1c0c7088447086a2ee47da8bef225625ba5f7c961088e127474290cd1246024c47d81fd040223942bd88cf02c614ac7fc48d78e063ed446b8bfd1dca3fa246bc0811ac2235c3818fb5088e005400d8bb902c238445f788e5012e081c653806d20ce4194742896e97733ed40418bb91dd23b9683786f312dd235e85c8939088e020c040820b0bb2081447288fb027e1e467728d2902f23baa381c44708723e9c381808111ae1e4448c48d7888e10e446b49278126384246bc68921351c0e22384392172020438181fd11ae1e4634482be8e07111c2ee84470f221274040857b124e1c0c0b081651af11c0e38188d091af438c46b83a311a5438e1d283b712152356468809311a9249e0418eeb0e5e1a2477747918872020c10582071daa42e43818081002a006c476839f074623ac4748e111ac20ae411c809700da329a381c49d093238440de8faf0f1e16a2223d10d0f3e4434223912f178e3ed488b90e30f221c0c47d88fd0eda41bc47c4703a25e37b47da8bc70126249c491876d0e0624823c8d12f1bda020489a8d3c888f44bc6f680811a7a101c3c88447226b44d489bc097190944368978ded01063b0c0408d3d221a06f47a49105012e) (ReplayFast.packedGroup 6 0x18d441a51ff8a7a20ca8fec5e50bc2009c2398471097a20228fdc5cd0af547e625e9088a3ef12f423851f38a9a075281fc6db23e5204e81f8812a347468c2c851358e2a44d28f1c54b0a92478a130c82310250876130821ca3eb152c2504835905620d28f9c245065106260c49168a3e300d48f7c191011947b639485bf0acd47ae41b8846a3d315ec2bc86d50e221ada38dc0af238d103638d840d0ec5479e205814c855f0abc82d51e5908620b28f1c5f30bee1ada8f0c84d0925477e43991d4a33f1f948cf45098a3a142423151dd832245a28edc82b0fcd21ae020886aa3b3120c47651d78216141a8eac6350c9d474e36985fca3a312c43d251cf82aa14fc0db859110aa215c3f2882b0282001423151cd86e20caa3ecc7d910a1472e26c8504a32316d48c844db8a8215da05bc0b709fe136a8e4c7ad06b6201418c51c7836e14fc0a049af895a26ba8d8d1b1094104be0979154a38b007c12751c380b20d528bbc08322ed47062d9855ca37f00d404651bd855e02428ddc7d30fcd221e0de8886a37313d423051b78c0a2bc28dac375050946ce27a9179234e1186256860508c146c631f863d0d6d46be07480eb0dba0ca28d6c6db065d46ae0e38148a35302bc0ad8882a34f20ac42551a589ea118a8d1c83310a903ce2fc914081db03cc00b80ec8a9f153c35b51a1881220628c1c15b2305467e42a8590a24700ec891519d86de1b74195519b855e41a28ccc40d0e361da28cbc5e10c1d46562688502a3271fa424951918a76157a823c131208d45e629d9178a31f16448c6c8591059462e072832a844718bc111862a8f5f209c3d7518989aa02ea8c3c0af02be05028c2c355020a04240135183815e05028c0c03d011545fe25187290ca945f600e806ea2f717c431651798b62157a8bbc4c120a945d622b91738db217f28b8c7c5012945be02a8026a2db20ec425516b82a245a6020808ca2cb1d5c34b88b0a2bf0a3c8345157902e2072891c05522bd44860ba802f011144562488562912f060444b50a98bea17ec35b5061825209e281fc8850cd540d601d8ee580aa4592522d0450a7a050400687a4935f181423248b5910a20ba456c7290b7627aa452c0b50291228e2179156913f0114275845c913b12fc2374897816a03aa336c5430a8a17d435b42818c6a0b1c336427984f20a041aa474f81061d3a43cc07b10f1223e3739122911b134481f4887805e44523afc4c10ebd220e03f912090fb1ba4522486b81024182432c52b135d133637284cc8df31b7c37c47578dc21d5a3acc6e10eb11d56370875488c3112c2304465889611920a0c07f02810c76182831c86330c1418c409580fa0252231c44b08c520961f69034811301ec0444819861e3b923e6c8250f991a5e44b8696866f225c19b4011903200423fec8190ff91fae40c87ea8fb320643ec47c790321f1a419c89f10651fbe43287ee9003221c40047cb910e1f2a42dc8a51145205e45288168fdb22943f64803915a200a3f8c8ad0fe1214e42d88b49087220c4214841911e21aa41dc88f108120ae447882a8f4b22743d24839913a21f241bc89d10a51a5e4468696892720e42494835906e124a419c8350925204e41d84928f4b20cc249433790260cda008c7a50021424e04181d0a0a31b9c82850658f3622e2404c4d91011417e3749092a0bb1bac85446118dd618423c7c78f20c940ee373905c94871b9c52150398dd6417a146c6eb0519052e041814a828f020c0a3414d810605320a7c083029d1d863748760871f0c3c1c7438d861e0e323b4c6e90ed11d8e37487628293020c0a4409181020242045c08101151bee37386fa8ecf1ba43b340bb862602ea195c30d0655185637586148c1b1bac30646c98d9240e281bc6eb2075183e375860e8c271bac309421d86220872046c0810119250e37690368a031bb428045038dda140a283c6ed0a0d1aa63548942a19f1e4c867512587e2449258dc6df1635220644088599106216288ac07b02b602bc88a8088a2cf015401c827d22cb120c03851638de618c28b0c04709d217ec22e514b8a8a452a8afc48300dd457627a849308c620d444f8828a2b712542bc488590b622128acc7530cd9455e21d915580a2014c1aa496f810225ba8a9c6050c554546040819b006a02323dac8190f6901de3798af880eb01d4009807691171b4c3a448118e5e158a129c3370d2e222c408424b84a60064125514f86de03a28a6c4d30aa5452e2a186b6a29324c432947e5913e1f920acd1471a7e34ac0ac8d86a28f451c0aa816f1ded451e7a781631d891ee644f87b8a28b08ec143514385363efa8a0c04708b1371e6e3816502ee36da6e3cdc702ba377a89fc5410af131460528c50a27b1c643b2513b8e5e194252dca59149e1dcc52d4ec991661e0a698c6f31b350e2e187840b0715348e691816d02ae05c46984d239d9205e40b28d229d9335140b08ec8a27316fc2b15135861e0e2a3f1c72b0e5e394a1c4c30f07111f3e3f180c9113a1f3a282c6ed0a09445e26886b6a22303fc20781cea21b007c12650e393f6077c4d05071810241c2870c5eb0c9d437e3d887d1913e1f4284fd09f0aed42fe27484e520dd42ae022845ca13f13a484ec4e52119426e2d186ed0216141284ac02f005630a23e9c88f0fa520f644b883c8edf15043b7508da0de))) (q (q (ReplayFast.packedGroup 6 0x126463081371816080c8894c0b923a0dc463081370b124ad4186801500364afc96088d125664af40de85d3181609e4961c4c700e14b060ad81631d5d4afe24e85d90af6439c10952bd923a162495a88d1256606f404d85d31ff5318648e8129256a4af40ad809718c14af607f891d0252162495a88d1256606f404b85d319ad24762c492b506e204d407f891d02ab3cd470b8155036a234248ec083255e37722c4d2b5010623cc2c48ddd123a4abe04c8ec6923b020c47985891bba0f3c1ee92b50412247449dc09b1dd12476041868f1e1642d449148f381060204957458986e224742c4813506960d3c168868705b5162648e83d9079e08240fd85890932132495a849d11e624ec48982ed1c2e06f404b8fcf1f5632b42d485a50d1e1a1c242841124b61ab43b1491da56a4af410481fb0b12385c4798093123916262c488f4a57b3cd495dc0991c2d4ae695c8df3036e391295cc1bd036a3d8295bc29b1fa14ad60408d66a567162446f52af834e082495781aea233067488c52b1894e0222479c589223a04ca2c4c8f301b60dc40fd92af093a12642648487211e4aac2d28588a55f036c24e8371033a0cac51b86dd0aed4ab60af8d2e91e71264264848711e612741b88137136603fc2c482132556439c2bd48f3893a1264071812b0af24aac2648079195a025c70b407988ee020c0408079185633fc697809f009614f46bb868d0d0e367495684a3096a48042408d8c8b1302042c48c2b1b3633fc2d9809f1b421a3c6bb45898b12025c0528e451c4a16cc3478e4a8b13311c66b809b0b6632ec3478cdc8b0b16142c488f2a55b02046cf8cdb012e3922955c08119aa366404b8e428f0b1e1487c52a989e2168a953c6cf0bcd4a961a58502910319bc440858ea54744c483580748f8b06f444187c524a54a8612f8284a53f0f4c222529d80720c7c13f8248a5270694949529b8322022a3a1c7430d6d4a662a084b90b9616a2949c03f25254a5e8379214a52b00fc158905aa5270ac404552918ba61322947c797042d4a361b88326a51712443345289809e26ba943c4e30a614a1614e8088a50744c44d652818eee2b52886c013221949fe00f844908e111962568464a4fb1d4c593527b896e24e293cc5e10c1949de3a986f3161949d603290df018d1ebe3d7806494db0c5c5365273806a416a4a0c437128149c60e2820e838702e40e18148a4df0dbc193526d8e5e18d4490427586ce017c13a505d88ce4172935c2b7012149a623d804d09ea463c231526782e216d429d84a310214996240845488cb013423252638b961322930c48108ad4906242806f08de0cce08188ea824b4904044411f824a0ccc08f525f86be1be28e1c05723854976020845ca4b7040c282525988160e228e2d1c500d9492601d845ca45f12bc91751f78a4a1afc37c4ab98ade1b543a3478d88261d9a2ccc5990f1a1a1c43e4a71834a022a537c50523ee140a4e8d0a9139f011c22e43a1875a0ecc1d08ab8939b273c53489cd07262742534c9cf072e0e745344a67854629ba4e7c9cf14ce0ea45385245852e42647d849aba49226aa7c3d2451ae93e0e0ce83e694e70a847bc4a6f853a3e0a32ac65514ee29bc1c98a728cab1954538839f14d119561cc83ab14cd193607f81d68203038c7c340fd820203f4013448d8c9a123432a4a2f81f628ba92bc19d0e7e15fa924c29b136d08b6137831704590e0640a83809fdb012c0278c289f2f041c0134f878dba0cb26b9d2491ae5362615182a11f0d26de4db8fed053a3e3a4dbc29705263e5a4d5cd531b120a446ad45198a3226dc92b89a50a2626aa92bc51b0a2a2be24dbc51915de268c2958af28a33146492b89b50a4e26da92bc52d0a522c6228cc5110a2e14644de525585c6095c5175253809e12bc04a4d5385360a5414c8d52a4a31b1c1da831b0e6e1eac454524f8d8e1cc2926c8151141492e027804b1971492614f8d50a48f015c2384b15808603a2589c49d068e2c4602d892c936326c4432850f962214542878b1496232c4c2908b1890cb1494432851b162149166bd84f51aed490e0b1853d0281490682c855ea47f013c2324109821203fc037523d8e2a0e2a91dc035055d48e68af86508b271d4c2c95237834a48d61558090a467005c0464921894e2484044523189ea48be0278462a45b15340e385a4a457455403851878a7a461a914c4e322f1473e25584f5239d10ee096843b042d489e243806ea44b0cf409b4321864203a2911c2650c1d078e07b81e30245488638887130941116e843908108b5487e386912c8d8b1b142ad87328eab1c1c3aa521d8d8a0d8c1d59106a1a31afc292812121a21be290dc3f108454866339876296030f743814aff8a3e1be251bc6d70e050e2e0a2838a946b2bfc51c8a370c2e28d257fcb010c4a187c57f4b01960a186c580521787e243663bd83650df243642114e9f8a763a7a90ac54109821282900c44b2401484e302862d8c5a1e8c417476988261da28f3c7230aed19ee3d288710ca1125e24b867b0b46104c3b148a5a3ce2292908c1870a8e15e28dec03d0342022a494c4ed1251066e0cd91bca41f058c29e855ea41b124c905c84d0ab948260c081c7114946ae2a691aaa40f0a847df51e1a2f214ec8f052058c7e18f427484e50d6d480e08c80c88ffb1ff443d5201935e) (ReplayFast.packedGroup 6 0x20c0408023002a074c10f824f079a0b3c15f893505ba0bc4183891f04ae0fd40ed88f721aa10140e7895701ea03fc37288c906ce1ffc13a41db812637ac0ef81e703b6424446441d38106020415e82c105e20f341dd842b07a6247c495893511c2095c1fa81d311ee024c0ed813f1ba1074e1ad8305010643540e7895701ea03fc372880f11921f6c02f81eb017e04720dac9050106008c00a824d0a5a423c0da81d311ed06d60418081044a417469c8cf7036a3492112c915044a299c85081e703b642464ae88e101b643aa533c08714ce0a8447083cf1f7d423e48a92af002a008c1268f770a5a24f4181908f212223dc0f290a105423cea850c0811a7542460419110a11f0054011824d127a020400d905d1a7233dc0fc809d12ba4b0c64b505d9e3e02646ff451d8a3a251403588c90a56148482e451d8a4e147482ec96721022542521c19d21f12596295893f8d82497a365c6cb0df5239e48282ef21411f2e20f83811035162604185888eaf1c2c89646b988221d9a17cc77102271c1c3ab40ab815624f449f808120ca259c08982ff057e4acc15e4113922a4abc08983010d221e5c0304113922a4abc0408023002a09342968f77040e080417c88e111ee247c043809319f102ae49f849901560b54089895d09921a3c17982f7120a14b48988967256a3f54289895720ba187c4b24113927e02ac16a811305e60b5417b852d922a23240408023002a006c482824d00da017c84841138bba24fc05582d505ee131c8988905128a18a44b340ab8226247c35c83ef127e436c0ec868f05fa2454835896706ca4ad47ea8427103e208488487cb01562324295852d12ba131c4a240aba0d6259c1b2849906f602ac4ae84c90a264aec03589571256423c37e83a7017a0c6a055c1d90406082447b88e10126021c0554113923e1ae41f7893f21b610540ec80810046005448283030d1e0d8408980791256093c1608391083e207c884889511ce232489889670d82497c18d877f21d22572473c0150036044402f88e68227241412b83610d721a3c1f7893f21b6076404092b705820e4420f881f2212290c495811312ce1bec89886cb0d9e23244b4921d12a1044e1829109120a0d8436f86c1066e0c6c07a8113119243a487b895d0a26147c4ab89510c3e41ec2338964a1d3241400a801b0bb2131c104894500e2238403190e894871a3c85a8a42a56f1a3c4828023002a093c88e8a4392ce290c26386291289290e87b895d0a26147c295895712a22324081907b06e2038c24281368d730fbc49f90db004600547d590e50d72428412646b9927e436c872821f03b20204011801509324adc3b585dd12ba132495d892b04a20d6415f84270722207c88483190d721b045218966a5774aec4b386d114854aee289851f0a56255c4a888c901c601ac4ca52b783b23ed485790b512ce4ad63bd87750efe25a44b5895d0ba643ba857d0e5043e0204011801512560d6437e8251057e0e4420f90af063143960408f77057a245237ec6b90d821bf44b350db85ba0b9c16a891e927f07640408683127e436c16e82bf057a0e4410f911d12ce4acc49e836505ce0bbc48f890521ca08e44b5892b07e61dd43608319215e108a959c21f0722008c00a83cd07aa0eec495824f12d224d4363835f05ea1c2c18c891f100a0fd41c050db927e1a0c0ec90daa44f04ec55c50db81021a1c15f82bd1f6a0e4410f911d12ce428411c892b06be1b0418c90ad103a489c47080f107aa1fdc49e90db1269489e1ef83d312d21dec49e50a181020af415f8023002a093c85083d901e2238288ec023002a42d4835824e927f1a0c00a8687244e24fc88e52af85c20bb4175891f255e24f288ec91512ba447449e906512ce4aac17082eb123e4abe17a8904a55702047da86f31aed489e48a8023002a021c470922712ba447449e9065040e259c464852b00f24adc1288f76a23b2454011801505da3ddc7da824d0efe4472913c015127d447683589668fef020c1e4908a80f3020403c8d6684571fdc11550d98d76436287cc73f0af5432638687569e1706e47834c7586de1b6c11f832c98c33eac14b8fb898171b441b948c183b2424c4604a4181ca15d409d8a4086e70dcc380491d8352155439940799c2e025c03c48e780da32b203cc079002a006c9138cac8573020411c82fd05710ee636e80e521910b3e1dc90b882ab056c76d40798106020403c8ddd1a5e4abc040808300f234bc6ee82cf0256239a03cc155059e036c07180810932302c48e8d430256239410180791b3124766308c0b02aa0b3c06d80e302c6247409588e52555247604181d1123a3d7a630cc0b02aa3cd416780db04064aca605d2bb2569247624e88d18b9615e20aac0811ace234448e82cf01b6055248ec0831bba020469792af11a30b3c0418081025623446ee8d2f11cf025c63a407980f21322468c0811ace0b3c07180db11ca04ac9558163256623442e98c611c2d239624e85d90af1235604d80a5188d16262049082859f44740418c0b1cd6377448e8589256a0dc495f8f0502ea4acc2ee85d3041a235404d80971e1623647748c7502520b3c47387750ee2238c87c88e4a23b24741b8849901fe080c88981369817385c48e8589256a0dc4605834b026e44742e985d904064b044688c61837a3f3a605c91d06e2)) (q (ReplayFast.packedGroup 6 0xdfe05787c486e70f248d04367895646921adc10302690c963b38791080e0f9a18ecec5037a3d42183c70b0e650ae636182b882b3348c0ac42f98106020487642f58dba038c8e642d781b623ca167c49d0932441410085a88573192438583a30e610ace1b591f684eb020c1df908a844b1aec37c41b581f20482078c097196d036636087a680d70d9435d83990e16108c885873080c301ac344806104ea259a030c0f1036a01ac24f80d912d219840308225126a0acc49e86810d120b5448f82e5120a1e3c1ba82b912d6110c495876d080a0e7c47b80931c690ace34090da844b42e42c4893d05ce247a030c96900c224f43bd822481b303c40da806b0cbe245495780d9127a1e5c7da92ab0de6318206cc65f122a4abc06c82258d123ed2078c1b500d60894167896701e20acc32f896905ae24f43bd8fb505ce0bbc48f910112090b5e32f896901e20e443238061077624d434086bb05aa247c172890506ea0b5c3b6877912d6257420387670ba644ca16bc3f50e161cc41c088a081e3191c24e876b0e7a25a433f80f1127a0f4c3cf83cd087223842bd895d1256429c2ac835f24a103c616a891f12d21aec1c8836521b60fbc21080f1103a238442d83c70e621c2c49a42cf844a0e440da806b0c8e09d43b5873d12d21e6c3cc867f0f1624f44ae896b21b607e41f9870701e21094470881d07b2216c927892a84eb41ac00a801b120a09d4898806c84eb06d445c9131127a2324177892e844b01ac24f86610e7a1d0411286fb12cd089648a92af036a01ac24f86610e7a3ed406c893d07ae238404392aa81b34abc3bf877512ba25ac86680d9123e249c47b41db8d820c620dac68d00d502ae36b832880f344a413a406b815606d40ed893d044a0b3c03c81e503e607e40f788f7119225744709093225203fc09a859b0b5603744ab827d00d625444a2850b1ef901e61678225015606d403c82fd004600541288f1e859f02ac0da81db127a0b5c173891f220623dc0f282cf21fe0bc604d8dea859f02ac0da81db127a0b5c173891f21b619f44b5825b05a2102449a870d22064494331808100f20b3c15f8391044a24ac1ac85810eb222bc34190ad0dfa0c6216bc08100f2076c49e8083225e3d1469e8ec31bda025c642851d12ba0b5c47b9125037a42bc2e88f4885af44bc84991030ba2247c1f790ae859f008c00a891504a24abc7bb4225815606d40ed893d0102087c11282bd21ca0bb448a427581fe04e2112c1b5044a0bf448a4225836a02ac16782251c3a026479d4225815606d410f822503b624f400a8274859f087c11281db127a00541508275a14207cc464806b08b1076e03c8023002a076c48a8251255e0c047bb4225844a09d416b80a31e7509d61128081214230c404e8d04844b020415090a119f2079e04e8c2283b701e40ed839105ea247c495808105f60f541dd83d3057a25a449a821f0e160fd40f383811009079e4b486c711c2127418c831d06be429c4b390810af9076e04090b9126a076c17d82be83b724ac0408023002a2454128839b03a73de49038d6280f30dbc03c893d05ea247c0e981db11ee1014180844083a70f341e883cf122a2384957830101e101e60408079122a08e417e82bc80f301e4470836f03ce021c850407986de079c0e9839100f20f641e183dd122a24d44b492af044a0c9406d80e511922544292837312cd089638583ed044a23241b187ca844b020404181a906de01e4099813500d6040c4a289570a22142c4ae857112a1079e0f281f303de23dc46488e101fe036c09a41d38106020415c891503a63cc40f981ef1192238406d81a683a70ebc1ca896921fa24d20dac0ab0106020448281b503a624f4177836104ea23dc89281e503ce0b3c4b482f1044a02f40d388e1076234fc0ad8ec485e30e441e083d9083e24d4470881b0e1604fc40a912c844b06d40e9893d059e25a40f288e7044a24d4406858912d6247c3b880930d1e37f2112c1e5010608941cc8ec51cea04fc06d88e0859f079404187f707b624d41128a37218223820f3c0ab036a074c49e827511ee0794892890506c20bbc0408023002a24ac12781e705820e4420f881f10362074884881510b60b3c178896b05f20c6c36086c712ce25a41bf878485f324ac49e81e505f21dac18389690ef644c44b343078ed60f7c82888e112ce0314853877f12a215bc4ae42f9817a24d404182f907be238409f90a70e7e3b2a17cc935072224ac041808112d20f94363870b12390bc616789350722020c040870d243e04fc47083df12d21b1c3b8831b0e6602f42aa81a8859f0e4440683c9078e25ac4b488e10d8e1c1c3b8831b0e66155485342758156020c13a89350816073c07f81e684eb020405581b5004600540e9893d04ea093c16083911256424c2c09129120a0d84177808307da079c07f81cf026a104c05e896b059e20943b587750ee2259c8288968859f207c40d910911560c6c86486c10ed644ac4b341e7836a005448281d303ce24f213ad0930b0224141b082ef010601e413a839107b60f041ec8969126a23841f681ef083e206c45582f912d61674852841312ba255c0e7851501fe232213ad129212612740418081086a24d411280ff026a036c07188e103de0e5c69f88d1228d0896482801503cf006c464806d03e6017c64141d3920a) (ReplayFast.packedGroup 6 0x4302964c311061a00fc15a8248a4d70664935463b8c764852963c183237d4b1616d8302a587071c0a752c197da0a4c5f152bf97f20b1c5c6406780d2019c01352bd892215928b7c08122dd4aee040804112594326187831321914ade1548d88a56b0aac0d5516f806a45ba959c311061a17e41284d8984fa36228b7c311062645ba957c6c7060d4aae09e81a89def3bdc6ac52918de61e0a8cfc171233d411e25382a3208d4a3638b86b6a50b0a3493c8449049948fe91f882e8fcb00f43f2527d8ea626b28f3d161008e11742f585f50c96452c8f35271a4421ada1d1c04d074549b625684f521221d4c934c82d10b2163a762c0b51d89147602684ad0a394476225853b106a424200fc4a3003d18b6394911c88cb181423e82710be218b4232418f8556063c048525f88fa013413887af135d446e4d7911b0c9d467e3978566982b1bcc27a8b188ffb11e460a45ab8ffa193a2c8c5910b55460e29f919f2305495e0ba83cf20b248a22cac4ad0ea616dc27a8594a4ab45a401b806f01ba23ca928c0312509493e2f186450d3617f2922c6f324f921763798b048b2316443f5c7eb10b9259e4b388469587365c18b86f3158546e623c91b8a3fb13d4386918d08c147ce35687489d9717c48f94857806605a418b80c69057040c283422b82e60c5c11580888fcb0aac765415789ea06dc2c8853f02ae215442b87e5105647f40a051cf9b361bcc6d74b5f96be2d741aa4d89807245623fcc4f51b111f563ea87f89def1d4c6af4e6da51a01d2733c15b1ded30562dc91ce9827304c60a835497b7399c0b081791cd92f665ec8bdb06a949060b3816f02da3a9291fc8850cd148c60a78149030a0e2290fc59b0a0547ce150863510f11d0e39d874298e312548ad89770af531760ca832307c129ce5398c7102b631720a6d1f3029929162dd8a44a42f43f409b5209838a0e146e846c380aa12143615207869e0cf409a51fd800a0d9a8e8c33d23a147ee02a84850e0d47de29285211519474619d82da8e9f1d3c0a4479f8a82065c3cf51cd97322e6c35b51c7812e328289fc5cb227d469605a91a3830203a28d0c0971905464e04b8c80825f00dc038812f00e90d061a983410269456618683110491451e1518ca8a1730c3485c513b904e1eda89cc5750e99411e3959046863f0a9c18f4937886e24da879c3e721e60f8200fc729208d006600f801900dd44ce36d91cca25321342b2512580f614fc8c991a888e701542395121812e325a88ec6350c95444604b8ca4a20718d4881510b8546384a881c72b02e62482880c173011143f610b80ff04252c4e1538b12a1ef0a846ff50ed825601d2875c4f5119143a62a7814e92d705e44b546e38e5244e2370c6e10dc619a226dc5cb09b537460c38dd0a1cb065c2bf50db82ea43563948920a1a312ac53350b1863642c408f426584ca184a864c547029d43060ce857ea1730db41aa50af8232057c06448138c6a204a853c931091942967f886052009428639781650ac5133607c84cc8f131e2482f509984b60a12848c04d06cd423e31a83baa11b1f948e3508b8c6a12b43d250618c6a12b4419505d8e3a0e32828c1a10af117a610d85e8a09315048fd50478c6a194205cc0b9004d3dde1868311049d3d4631a8fb29e9f08e41b783d9064d3cc60d282ba9d97067c045427784fe09dc1aa4ec583160532093c4f50b21043e07f83548167049c059810e9d870a6489d467b8c6a19ea005c00b01993a16296884724cd39ee3a885a89c6b02e40a747cf822a16ac0a980af0f9d16460db853f0b2124ce933872f126537462a3814a9b1314ec2da91a294cf01fc5334d23880a1102630c0851a46451a629c53d02c6158a589c323032a2c0621b83e895ff2bfc0bc81751ce92bfe7a781731cf529ce0b0817318a529a629e853b18f111d6375847494cf14fc3d2431f84f60c7a2a8c8370b1d153e2a8854e948b1bcc29b431f863e092a40cc4011031290636d8328946f1d140ce876e932f12c48ac497381fe04d21f9c4ad07e525ae151926c845b00cc116436186c249524b4c6a523f9259e03f8a44864b43bc192406b8ef601aa4aec4ab24d10e861d08a68910f14fc443495786d643424a8c6bb242d2236376888c928b0f74520493da076447249ac4af246124be1c8924492570a6c6c4492785364262432c11110c9247e1518a72923b0d1458949158d7e2bfa0edc35f03b52416257923e87f30fe486448f78bb6495a1e7c4a522410ee61e783b891e7010422b410186e20402473c6d716012386081907a90131bb440448d18a8e061c2bd48c98a7616422c9c5b30b2522be01b87070256060439e88a324e1209627a87ff88f21bcc57947f7838a10bc10947db896e12147f547cb8bc240da3d3c5410f3f173c2bc418d831a25ca3c2c48311ad1d6624388d68e8306141c281c5028d1cf639e806f20c201c239ec05300a2411c13c80748e670a84044471b89ea11e44fe470d8b7213d425585908e0f00dc74246fd80724122361c4b708dd19fe01a8055096e4902330c18322d115ae2b584a08b57054c38d459d818a265a2c4c4e50ad24232296c44b0a7612ac3d2451d88fa480222ac5eb08a910ae2a6920887eb00ec241845687e701f4027847924010f9627a847915e20efe2688500877714ec8e843a388fa26ba1c0c4b92521)))) (q (q (q (ReplayFast.packedGroup 6 0x4142093c5b9024d14be11c8428836b146c0da436784b2009a16fc2df09fa455c210430b8bca009a184c7170ec10abe27a85b70a5d07ce2408cca80230c24185801083134ae47638f0b1bb9055e0c4815703e61cbc838872b03eb1a3c7ed41f3807a0abc838815703123f64396868f1fc9062601e87e502ae41c40c48fba824f14fc0934189855e3efc3948652824f06dc23c84ab024e0d9c42a80052119055e37181f302ae17ac98f803d011a062482d90710fca0abc43581930d1e1a1c17f82fd20da1d6492e8481098e41d4072899d0f6226fc64181f903ea26824dfc9bf0be209c479d8fe5083628b24dfcf851e3e17047be499d9f7e17c47ca8ed11f3232647c984a30a7a01fc28e498993f6024c55246e382ae17ac0c487e5071a1c7c82e808120da130c25041f382ae17ac98f803d20b6064c0f9875924ba41d44ce906d098e1a3c17e8acd2606289c567805f0a56322a0f9c1570bd64c7c01e905b24ba41d44ce81f305fe2b222cbc69b2109055e83887e502ae3eec3f2803d031202340a89325055e3efc76b853d0dc6213c41185968dc7128c37186538d1e3f022cbc03d055e1f947df905b051e12320abc1570b2e194a3d8cac507262b822cbc03d0b2e115c24393250f6232b404e8e168f6300f415793250b2e115c24387b11966027470e47b1a64a16f429e803d011a054482d828f0946429c2b145538d621aac2a94597a64a4c7c01e905b03120abc43581930102165a329c157264a4c7c01e905b03120abc43581930102194c2cbd07509da1ec422685fd0bc60bfc4c481d10972165c26447b1937e07cc17f8ae48ca702340a8905b051e0abc435926108ae11dc2438edb18da3b3476f8ed90b7a09c4016811b0946013403287b1109221cc3294157831241c476e9325263e41c40c98fcd02ae4c843ac925d195e41d408d89be82af3f349838fd71f8a16e4255847902ad4c8601e82af20e24c7c82d886b010212e499088f3099241d427682ff0bfa26242f18596a643121c9905325a0e2064c79b8193007a0abc0c48f3b263e02340a8905b051e128c85393270a7a3b1c99293230ace1dac37984dd2606115c2638b24a64f0abc79d84a3011a05442b18f35264b16ec991c68f1e7d44a68948876a643386404e8caea23b06f476050e3895644724c4d0e303ca07cc4c4531f807a41c43f282af0d1e1d2a926d07511e50c7618e8deea45312dc250446b9012009c235810d0a0d46c6347912a8b2f165c250518386920cec141512d90da0aea4b1d1e32361196632c84a092b7011425c84870eb2115c36c91e309ce46c24aac481099123f60de91828fd713d43f548c9a34e48a23f5d1870fd623222cec0af02ba0322061c0c301821672061c9790186276247ad16920d2066415d47358e161cc4926912c88530dbc05544258e6a1a4c39b433188520cc4212478b8f164b8a2c2c58512c625542c688f48b0b16144ad858711f94c4602a84830076448c03890890f9611ca386c03b0e194bc601d848300aa01ca957c27304de3262752c16f02ce3a92497c92f262143ce3ba90f2a4af0e7c9574d2b852634aa316c4a30c594346252925690cb112c86847cf80561f3a035c3ed00d5143e432850e850312d414048a5816a2292959c047256502de2a480b68167014405951cb82164bc2083c107239523be8e188ee910312c44405275805649d2900c4ad240147a624d91e8a63b1c5c250531b830602323d9c7a30f654c6625b92f4a12311ec848525f805a497a98bc4f5236f11e48db53158db213ba44bc547008a13ac0c6907d0406225a943c5b1250d46be03a917d235e08e407453138ba23ef288ec47b2239422e225908a972b380c5ca8b9321514c464938fbe84c318d413091d4a61f064c93987590db2121c01d807104764c2c277930d8d6217f2985c65d20d94c2620e8fc0a60f12dc24084c9260b1a3c2ef469d8d621a742775303a076223c85553018de6181423c8b04a5ff12dc2408feaa5fb13ac97dc04524c14be62b888f2a07319e481c52f78cb6474a97ac46d248e4652979c21104260ddc09b52f18b364652977c33b05a145f600b917ca5db04ac0ca820e916b4a2445a92eb8c0a18d4256866aa5d314f42d892e7837a276a8d9c47923654b962898af6a5c719f42088762936f005c00e8070925724ac4db52e182ea3b2a96fce4d2002026c6d1518d8806103c10a50f38eda1dcc5705099868e1ad4281442d867610b420490f292d30bdc84c470d8f0a120c02a896922290d9e1b3918d0e194b7615192db82e621e296cc03b11ae115c36c92d78bc617f296ac4bd25a7015423887cb00e14b4624383808f3f13ac3cf52cf802601648cb8458a4c7121c8d1486d833e21b2912c6351d87128c76151a38972498a8c7c3df0e95462604088f3217f42fc90a51158f0a45cc1fa4c53894a314a329d1150ca5276e25984f5231e48ba0bec31b02fa1fbc40549d784c6009a4eac6fb22561a7419e860e939b17e43ac43a182c205cc6db439b939a0e841cd89d5072a275a1cdc3a70736276a695c29d1f4d297e04d80a51871282e6c38d1302be34aa175c2eb14160b8450a42eb85ca0bac52f4143869e4892082c105028603548c444d989b2041c05d46cf8d9e43ea189c037061a0c4c09591a2a59b0d0c19c8347068a2d7a961c54d061e0c4c96152cb8e8a) (ReplayFast.packedGroup 6 0xce41a392bf08820f4c609868921f6305c6078b7d0de64b2450d826f17d50f4e2208a0d0c462a6c30c927b0caa4afc1a2834305b20f4c5c686a10672181450c8a6114c61a2432e90fb1562189455a43d3888228343118a9b0c324afc1a2834305b20ce4187830d237e49cc33d860514322a8454e82ef15460f4c22186890f2e3efc1cf8ab68cf72a6c30c927b17e5110650686231536186493d8655257e01f41a2834305b2191c3488441096a274c8df8a0f0cf602845e6467b8c8e1abc3509151258e06643a68c091776300439784a30a7a249433d4a0f8c0a22d450c862905de2ad43cd8aa293a7274c31a8759141e43824e9c9d310e1283e2538b69116a11e45b749d390724bac5c644418c8e0d141a182d9141e2df41a18339006a46fc93982b1180a121c22b807501ba2d4c2208bdd082e274a507c6470d661a842fe8beb04de17c450b46559536186493d8623068a0d0c50682d917324afc5068baf0c0a0c3c1868a1915422a74530826f17162f042f5865d17524bac43f887323aa123425384a3073e2e845aa46199536188c1a28343141a0b6435786a10672283c5088ba9166e1a24139876321f62ec432a8a1d0c32286c26387731429284604f8b40941f295454d8a0d0c8e1a44311834506860b6435786b5068e0c3c1868a5d043e3e5401f865522b24aec158805b096e120454f8b37172a09cc50c8a13141e284430e839f0726288c50d4a9f813e028426485dd167529765068a9f14ba027c59f4a5d941a2a7c32386a10d6617f45b08a5d142d2a7e32386a10d6617f45d78b37171611945b28b98953728343544a6381362de252ec2c7013e2d424e9c6af0d420c3c1868a9b153e0e7c1ce8aa52272274a32ad2bf17d9188e19c834505160a144e686548c33188c30c8a5d1556197430b8aa68c33186430e8a630cba2aca311caa914c22ad432e86231561195619c83450516121c506869106720d14145828506860b645e2823b24e62fb411d8a0d0d524afc52e8a610c3a298c3cd87930ca92f1619c83450eb20a2a5becb7d01362eba5e0c0391eed2d4e5a988f2971f20741984a238f361e4c5164a1f861e0c34511830f061a0e641d58a1e96cb12048364b538d421ad48a884ee967f17ac2f88b3f008e3dda506ca0d16a51956187830d07c619545b2809b17252e365b4809b17312d4e3438bed16ba026c5c64b4b8bfa1d62506c681141a12ec5a292730d661a8435a8759090e17f411d88f300ea41d42774b45a37e444c24392f8941b1a0c5a28a0d14ab2954598809b166d295604f80a516a9283619c8345168a0b741458b4b1f2a283452a80a916a60b7434083390686110c35786a1061e0c343a48bc11f7d2d4e19c834506860d1c3408f9317b129563408b4e941b2d1419c834505ba0a2c5a58f9516c21a8487d8a0d16a62cfc2f88bc514a928363238f9505ba1abc350834306720c3c186809f01522e3c3a48443141a2f0615d8654941b191c5f285f1057628325c7c3390d4243ec5c78f9317bd2e3e7ca8b8f14aa1bcc5ce4b8f8be23e4c5e04b6184e609bc59f4b4b86720b7435090fb0d661abc1a18b8f0bfa4a543a4844316c22d3c5a58b530e5610645758bc58de62d325b0c0a904e60b7419c8343068a0a2c5c786a10d6617f494a84430d5e1d241a38b6117b22f7c5e4872b083228b25b0c19316c12e3e32e906896c30d1435086b5068e40925a2c6a1068a1ad41a38b450d0e2e3c04e8097178a2d840c99025a57601047f4805b09de49827cac03f1eed2d163438b4497432e2c5d0929317253e4e0cc916892c717dc4b14f8580a601c2762c65725ad04e62a68ec481bf0dc4106813506e2037c243813881bf037c1068bcb08ad3c46023845694cb024c5324eb78a8212826c0cd810e5235f2733c6a709dd022e01a808a9bbf09741424b2b84fa2caa624cc49191a025c6fa4c498132028c6244c03814a026c6244bd3893e009a5e5c37101c604d25bac4b322492cae01c910d00e127be61282711aa127b64f6816302be34824f6cda902b63ada4e5c09b1bbd27262dd85b11b5d0fde68b92ad1b310e0e1fb8382874b0e9418349c791b6009a0a6c9c7029a27ba4e3c9cb138e185c4e449cb8c3e18944f648ab84720a121fcc8ab07f127164e289ca94af3c143798f109417147c3bc90248c4f189c5058bdb02ea399a505c627141509e613c812e94a711cc23784bf089128d62bf90c30a8a15e24e2c9c50c3a18a44e449c5938a187c4f049f1828e073a4e5c9e3139618844f84139841a04e2313c627146a34240b28d18946b0574878462782e62f6a30dca350c361864313862314ad186e30d861d0c42295230dca530c522caa0a6c9f10c36272a0a3c14d028d2d9e5e58b5b16ea05c45b34bcb9796300c0b68bd2979705bc0bc8bca9efb1d4c5944f0b812e32fa76fc0971bbd119e233850486cf027c618425d84ba0d9a16fc3ef05bd3b7601584e3215d3b6601f808c9da311e43798b0a9d8f117c30284f508f2184c4158af09d3f11e453d4ccb8f0a01c4268846f08e612fc3e547eb895e06f42d887ea993301d48be914f235d2b9696a931095c312049308acf8ae21322564c4a323d92b160dc85b50a76289e23c89da8cfb1bcc3948b2485a719f416949fb8c8612824dfc5d10d2126862dd872918a526763948e9e8fcb470c01346e389d6)) (q (ReplayFast.packedGroup 6 0x4c7490c43f787ee055452d48898d8222221e6c36d079a110a559c77d0efe0bbc5878b0d219e28f2558d1271a452aae0b581711a252a9e026811900c92a8e34085fc954336c442fc09b20150fe61fc885e95370d3c54d8108953b00ec22b4a9b80720a1254cc09b200d28ae3ba8a2a94e712542644a638ea62c32087c25b021d295e91087468cdb227c83e91610cd9272e27590e492771514910857c8ed31e843b482128aff176c87c415ba076223c22e415594c6059c0ad8ec102ea02f4042815102aa189c63b857f1dd610dc4e582170262121c34786872362295c968893a939705d40aa815b0afe3bac0b38ec114c631dc2ee85d3090e4a8c52b868712773c347828bbf177a1d6401d873d14460d2c77d85070edf13d423c8af28aff05d40aa815b139505560aa816702b63b0453180bd02a215fc5398c39017a24ec3b78a9b0bb210dc4a0821321fa233c09b493b8bb21cfc39d893b013631bc21b8941042643f409b92ff0676233c3b18541097244fc47085a292771a1c54d457f82ce056c76087db0afe17640b992631276198c54c8a9d1bb237846ed894109ea11e43028759090e20ac54fd27915e12a7654e92630fb6376c2538de11bae46e414d91df10512a762f58758953305440ad81671d82498c49d866302e6121c7f5809b092a111c54c8a751f4d2a663ac85eb02a2056c0b38ec124c624ec2ec84871fd6125422387db0cc61a3c95190ef153215fc2538087142d2a6677e8a9f1e0524ee0b3815b1d8205cc0a8893b0fb617643438ef91e023c544a0847909ea121c098882b0d1e44ac57986f31e3924ee2438feb092a12ec2238a751df115fe0b3815b1d8205cc0a88a9912762a842bf8fbf15463c643438a9c95471f6c77f85d90cc6026c77789410eb24b4424392791e2620ac98b457f8afe1d1404d868d1f4d15fe2ec86810ede111c2bf85450d1a1a2444787611546026c7784aa395462a7c04d8ef29547026c7764aa19276059c0ad8ec10bb2298c05e815114e631ec3a28a37088e430463c85450d121a0463f888f0ec231f454fc5b724892a7604d8eee92772a640ad893a9537297c637493b9e121a3449d4a9982e6056c0b38ec114c637640a88c391bc61d14223849520810abe37982ae94c7056c53180971bb92a5e3a984b114f3181491f83a294c7025c5314a778dda1bac2364a63814a0464531816702b63b040b980bd02a229dc2ec805d1bb2375c21b8687042e084c87e8de5026e497c4678dd3070244fc226831e94ef4bfc6ed4a758e8a1cfc3484a6382b605d476f4a61964e2ca43bd8ae28bd318242f44a5da296427252dceaf02c639aa52ac33f06760752389c0c5063515ae3ca865b0da6488455c87470ad63c4476247118e261c44521c4c509411dd63ba8a770eda29d23bac7750ee22a52515ca9914f21dec54b4a23896e12149694a1f8a761ca48e04a1d8dae0caa4bbd22112ed286e29d84b1241928662a08a428a6f045c29b4a17809e1e72509c0af1db91c0e13e8b2b209a01d412486db0e05115626e8454942300ec5724a0f8e160e0a141c25b050519ee33d8d3a941b12e42a484a093a71204079460b8b6e305202cc0590c1611c24b6c53b094645fc39485b312af482c43b492d81fa04d2492c5710ada15d484f491da0d24ad48b4479d8c6a11e488d458989d21622367c7590bc24452359c6f3122d1abe022845d016e258a354c2711e5119ee79d82a11e3d19561b281dd83ba486a311c51b03da4362060c1ed018214943bd90d9066a255a1bcc3790f3a1b3a207c40f2309043e207810e8c371b1c1d583188c3300dc037458586c6202c85687a9103a218c08e4387828a0e1a086c10d1f2d0f8e2688a6e87970f2c89a43d3813e322a188d0691e6245a20ebc5b708f649b2030c3d303ae0c44030828f25664b021e9c1d717da0c44030829b17e90c461a2834306720d1c2c28b5e83af16145ae80610d1a075c1508bf483af1a345fa831100c20a3c5f18d8907a60184147868d0d1e075c2c28b5d1682028c5e143118b0a0184147830f061a2f8c188830107c62d741518bf086230c441868047049116168af806083af10dc0eb43d38d5e1a84346868f0e91075e35786a1061e0c341f183e1033a1d1a030c3d30d661a84030868d03ae36245a541d787a61a345fa83d300c21a8434686b31696186431a83d305fa0bfc0308a0d0d5249ec19c86a10d1e43ec34686af256e00e41538bc10e9217ac24392cd00e2129c024864f10e2209c5fd8bf10e56075c56b8aeb0c3a2ba20ebca1f0e562fcc30289af0c522cb2030c655259a2d0404b81d700c2011c1e983390d421a3c87d8a0d0d5218641a2834717621614240805b17322e7449686050de625b22c2ca0d0d52186431a84a7008e450422b85eb0146193c5c388710702209c1d193191731075e1e9868d0caa188c5d4809716f101861a283d306720a2434686a10d6617f434790fb06861abc50687630d521864030861b008a0ce435a8347098e12042278505026e26c46068be7169a119460340618d421acc2fe834506860d1c22c845d098e130c240907b00b624742d1892d010601840eb8585182217c45f4465587a61acc3508345068e4aec02d886b090241b434685fc8c471a345a74619941a2fe2220ca2b14b61dc43bd877d164d0f4e5f68623068a0d0c50682d90d42) (ReplayFast.packedGroup 6 0x81606f81e315c901a61bd877f06ca252c4b48285050e2ab41a783510692096403480df00ce23bc40f8107112a2bd4289893e803307ac57e82fd01da2b640ec90cf161e1df47da8ae918162b041d58331103e442430d821f050e0064034845a83d72b640f5835906ca2b041028b0c83d70bf40768ad903b207ac560836f04720d5c5878205161a1dec7da85db04aa2bb416689ad0412080c4f28a03076219547d3881b078220545078aca859b1dec159852511363fe485e855b03c6109c4f28acb07e2030c501425595b21b740808329135a0e441e083d91596279410783ed2396188c57a42058f3242d20f5c1eb0d8e1b0458790cf161907ae17e80ed15b207640f58b0f07560b343b587990baa0cc4586881f2212225430d893f043e0a1c1b18aed007608144d6806f0a3601448ca8af4840b076417e81eb161e0eac166876b0f322c34198881f221222541b18aed0dbe1754182837b0406422410282e114062bd412a8a2f15590d8e159835d8e2626b417dc20913c90b367da877b20d62c320f5c7950cbe07ac1c883df0792279456583ed100507ae3a58fa70ae60ea44f240ed95b20bbc17382ed147a2ab454182cd03d61dac5598afd05f60df4586877b161e197c07685d90e9503b656c82ed15060bbc51e82e7155a0b340f5876b08322acc57e82fb06de2b041bd89ad06fa2c34360877b161e197c1ae880b0f520b740ec83df13ca083c05f81b515ea472c57680ed0a4a047c02e80a5050e4a5468b435da20e0c6c57680bf0ade463c4f2435787b614ba17dcad905de28f41738aad05da2a0c16681eb0ed6096c16e828504762c0c8358b0d0ef62c3c32f86910cf2185c58442cd86ae0b320f5c1eb103e442456c82e7155a0bbc51e825b05da2a0c16e92ef05c3096c142821f04722b04170861b15960dcc58742e18726081458690cf161e0a1410f861a85a30e441ec83db13ca283c587420583b6087c14241eb95b20b9c55682ef147a096c1768a8305ba0764102837b03d60b361ac8ac1042308e44b4420595b20b9c55682ef147a096c1768a8305ba07644d6836303d7078c565840905a1078e1f6842307220e4c1cc8ac10a5e2c3a061c3c7070d022e57e8b0d15b21dfc0ec852b06d61e840458ac112ca226c85e80c308460cc41f682ed15962a0c1e4923c81bf0b9c1f7842681171dfc1ee86d7247a2b2c1f6808b155a0b9c213881f1036225440a89150df22bb434986bd01ca13f4581832f048a2a0a045c08b147a1894581861f20722c22045c3dd0a5e0bdc54182ed0115006657e876b03b226b402e835d00322c3429589651132226c3d490bd03c6048c08f8a03017e27940fe8ad910c6030e1c880de803300648c6807504b61b9c1be80c3042a018417b8a9b06a9030e21f82d080332bf43b581d9135a01d455680c300322b6410b836305ce0fbc213881f221222540f58ac112ca2c348678ad9161e48748408aec83d72b64173836f03d60f7429780ab011608f438141eb98161e82045c3dd0a5e48f47d38a83072a2b2a00cc07506ea10c421f81fd0872279400c8a8301160b840438fa700c22d8c1d983b722aa2b04587870721cd030e57e876b03b226b402e8a030422085406180f715820ee43cd8aed161a0acc28f836b21a5037e0fe8ad907260eac565923d161d030e57e876b03b226b41ae805d1406085407b879b161a14ac869893e803301d41bc80d915820b344f289ad00ea0de406c8ac1017e00643478fa7237e037a00cc37913ca26b403a80d9158202fc0f58e7500323f040618ad9041e0bec10282fd1f4d08164a582e7155a096c10242fb86ba01741be8b0d0d821bcc8584205976a2edc207803501bf370404d8d1281b308e493740c386ea0bec061836904221112061c0c315820db406c834b01be081417d8239223e0c9c8c18379806e3262102c0c3158203641a580df06da0da45018a3d03be100c556842f023b0b947d340d981862b0417f83cc81870e0c1da839d147a0c540ec82050416083450189e5135a0d7405f80f70186017c1bc811d161a03643ee43b586ea0bec221438387d610042018405073a2b2c5568a0303b2082c10689e5135a024c09f835d017e03dc0df87f50fe6442440b831b0d260e0a1cec2ff0889077e51e89ad00ea017c0ef8c8681872bb451e820b041a03b406189ad00ea432a1b4c40505fe110a166c9e507220e741d483b51596206456c40f595060da43778b2905fe2b6430f8b0901ea0b343bd877f161e194c57e42cd960617843758061129624fc16686d30ca62bf448a852b0a262bb44d68af509a2238423492708ca72c0c3698a830cba252c3ca83fa859b2a0c17f8ad9161e0eac32940f58dde0b745948b0306d22a0c17f8ad905e62ab430f8b090bc2197418286df07220a9c2fe92f70d3e1b645878aed0ef62454159893f16562bf44d6850d10362bd407a85030b360b345014803883e207c884831b0e2602f4576856f244d0fee3888748859b200c1fd8093059903d607a80ff15c6203a39ac39907da191c15b806b0e6a076495549d78a36038627784d115e9034e1af894b127e2454295851315da26b457a835b11c21bb408184d101c2034c8e1835513ae29ba595c3ef08412ca63128b0c903320645874ae986b2302c5604ae595960dcc5564ae387f6280a56bc5410af52ad62dd8d3694b7))) (q (q (ReplayFast.packedGroup 6 0x2ab402e828280d72b6457e877f06ca252c48a8aed00d626b429581f70df21aec35e8b0f1606022c51e8c7506de08fc05e80d701ce02ac12e839105120a1402e82dd023e1f84198408b86ca1be435e8b030d762c3c34a86930dba0c3436f861f16121bac81c85e1155a4bdc1f782e306c2091421380f91506206c57a881509a213f412c86b680d72b641b28afd0efe2454576894b06e2040417a80e301be28f4312808b16062a0c11b824701fa01ac3128b0307220d9437c86930d76187c5878b09078a40e456582df1559037e56c83650efe245457680e318ea2c0c35e86f90a26034e00c8af481232c3456c8afd0efe0d940708091122a2bb2048cb0d15fa2b643bf80e1127e144c57a86ed01be26b404886c106ca134484488e1097a034c0768a3d003202f406e831b13ca42b40f88b8e80330dec0818019026903b658686c106ca252c594861f16062c2436c85e100c240e435b8aad0a962cac40f91090632087c76284a081a72c3456c8afd01be26b43bf80e1127e144c57a80910d820d9407690ad103a07e406940ed85ba0c6418d821f04de02f451e837b25422232069cad901221dfc1b2842315b20fb4565830f07d6037c4d6877f01da0bbc069837b147903865868ad915fa037c4d680910efe0d9444d90bd01c227940f881dd0662108c50183eb07de0fb407f8aad15960c3c07682ef05da28f4541820504b60dec3d08be106a9038644d90bd161a02443bf80e103f20cc2070cb0d06ca024444d90bd0efe07e490d842314060fb456580c305da2a0a06fc0910d821dfc1b2852b12ca07dc4498899113642b43d490bd06320cc4431821f05ba048c02e826d050e28f2048c77f06ca0e441d383a907560e4c54189e5161e2b2c1b9923d155a280c0f48091113642f406f409192ca245449f89ad15da144c06e85750daa0382045c9150c4a2bb45818245020101ae289813715ea01c402a88e0803303b40308ad903b2252c00c8a8303d62c341b2809115fa1dfc0458ac100d6279410b8213075a0cc440f8895122a2bb408080e3047e08bc11e8b030d7a1be42898617037e2bd45848a4703962022045c77f06ca252c36083a70662207c88488950d920c6c48a89650df22c0c05e8aed135a144c36c8af50dda13444ca908911c213bc94b8a1080d707ac5868ad901222bf43bf80191506076404588e701b62c3c3d08c75075e2c0c7e08649078601ac565408b83d62c3456c809115fa1dfc1b28019150603b40ec89ad042a14ac04580fb06623f0440f83dd112a089458740fb875e0514587409183d62c3400c8a8301da2b640ec8091160603ec10481ff135a280c0bd8391074e0e541d78ac115962c3c1b786d706560604403417b81ee0fc41b2841f103e44243ef86c915820dbc090817b12a22c3c1ee8a1c82f7149457686dd0ae2275a090c0bd01ca04842928aec81f703ec56c81eb161a0d9400c8a8301da07644f283ad010e05ec198841f0ef60cd41f783f107da2c3c5568a0315960bdc1018fa7135a0f1456086f3111105ee1d6821f1042200415240fb83d62c340488b030d7a006454180ed15b2076407d8ac102f61b7436b8aed161e1dec1d786490662207c40e889510b60acc39b89ad0ab60bea0bdc0fb15820dbc0f58b0d00322a0c0768ad903b20ca41968391017a06544f2808702f62b2c1e28b0f0ef60cc440f881d0fbe1fb41ac817f0ab62bb20bdc019150603ec560836f06520cb40ca89e5010e02f41c881eb161a02445818ad906ca03b40ec83ed083e207c40e87df0fda0d640bd8aed027e280c10189ad0a4a047c30b805d1612097c14440fb81222c0c56c81eb161a0d9400c8a8301da07641d386c9044e42b440e841f07de0fc45568a0305ee07fc10189e5135a021c05f8d5123023a0a048cad903d62c341b28019150603b40ec825505c2207c88481db01222b04360831b017a03ec10481ff135a280c8838aed0db215c434e89d712a24bdc58740fb95b207ac58680ed00322a0c12a82e1103e44240ed80fb038241a40e941c19f4e3ee4379868b1f8103ee56c8091158207ac58686c106ca03b400c8a8304aa0b8440f91090636279405f89ad0406280c1f8837b018a2bb436c8087017a076c40e87ed10361fc403081d912960fa4166869d09de41a422986a709a213542698af502920fdc07d815f037e087455680931a0106fe1bd80fd00ce04da07dc0fb1506279404381d9129607040df84f5012634b4556842d043a1f92048c1eb161a2b6400c80ed01210d6656c836503b204044d6820f036a0d468e58af481232a0c12a82e118ea0dbc40f910903b629040ca89e5010e02446b386f30bba35c20edc21f047e076c56042cd8aaa15cc2b789e515da021c35f817f0e260b32170c1d906621dac3bd8b0f0da617641b28331083e1dec1f68b0f1596196c8514255875e095458742cd95820ae605e8c7483d707ac3cc906a84b31c5456541eb803203b40ec90cf03d505161ca83ad159627940a2840b079509561c883a7158208fc21441eb95fa0df45418ad9161e1df41d78331103e2074884885b03d6421c58141eb875e1df436482b90c922b0456584250da215642ab89e515da0f0c8c540698d8e0d6490e835c803303b40308ad903b20bf40f58afd00322c341b2877f1f6a1e841ab8ac1040a207c44a8965135a0bf4034823b2281) (ReplayFast.packedGroup 6 0x3d61198243004d03be02a80510a0903b68f2853081cf00ec2a488d7262a115a072c2772455038653e8a7b0a262a0206fc17324a1036e34f91f281b3027c6bf40c1813e35e2055c0c1015605b40b881691a31035e04d8c5081a7302c84080ee818b128c479906d09ba17ac85385648187037481e40c195fe02ac68581771a8902fe4c885210a562a1a05ccd1102d635e2058c27f007201d48268371049102ae0558ea51556361a055caff1a7d024604180510171022e085921e80332c340608ac10d820244045828f00d62b641b280ab078e0f7c5658b0f0e161dec00c8b290c3e2c0c58480e12072207c40e8aad2212225442d82570632495c39880f50aaa031200ccad907be2c3c3bd83c715961c2c1f686c1060a05442d783650dbe28f405f8019100a42b43d58815103a224c45487570842078c49f92570e6214f416e84a30c8e030c58185ed0f5a137c058855f108e41140f28140818708ec06182bc818b191c10f85f1057a2c0c061c19f11e601a634e917280330f1c56583df161e28f405f8ad90ef61b041b283190636087c05e873500322bb417e869d22e641b415e40198d822b641b2831b017a28f40349107135a0dec56c801912e62bd4501850d03ca254205fcad90ef61b041b28555034615c492b8aed114e442444a9107127e26b428680d281572c340608ac10122022c0358ad901562c3c3bd80bf018628f456c80ab161e1dec05f80c505ce2ab2062cad901562c3c3bd80bf05ba3f040628b030c2e2c2433c82d4818b096c16e823b050a0cec34182d881872c34594861f05c62c0c5849039155902fe14783651f4e02fc17e82f3103e28f4556889504ae03d2060c091011601ac56c8b0d07b2030c587877b1f8203047d382fd0d0a28f4312861f01ae2c0c584833d232d030617382ef155a28f41b78210817f3e9c59582f315590246045806b161a2b640488b0f017e2b043bd86bb13ca0d9406c86f9018a26b4060851b15da2bd48e58a030caa206c40a8a0f15960f047e080d7067e0dbc8ca85d503bd035e06d903f1605031635d837101b62c0c36d82450cba035c52085fd020222841e086b115da205456580c505a2280a06dc6250c2e28f458482fd04be22aa06cc77b0d7627941b288931136216c85e81dd140603644d6820301fe2f2c576855b0d8a0e943828acb0782496206cc77b06ca226c85e81dd140622643d481ed0182108c1988aed07da472c5658af5078206d405e80d905de28f206bc24506e204045208aed0782156c1d28aca817f2c34035808b13ca0244587806115b21dec35d836501b6280c06f8b0301ae42b440e80e1147a0bf411d80bf01ca45144d6805d03da1612072c37b12d22ab41738b2a81c30d9430f8b0920722ab41718b2a81af1c4c18c831b15da087c05e80d681bf2c3456c877b0d7601ac1b28b290c2e28f458486eb04be037c49f8893215a02fc18d40df8ef61aec1b280bf063642b440e80df135a030428d835115d9037e07f837b06aa043c1f58aad05ce108205fc0bd017e26b4101837b12e5036e586806b011627940488b0f15b21dec35d83650caa207c884871306320c6c576821f017a02fc4d680d716062ca430b8a3d16120bf41bd92a081af252c36c865d1d8a17f434e856914850246035894b0f2a197c0488aed0e222ae2048cb0d15b201ac04580c315821b044f283650e2642b440e809107922b2c1f6865f0f2a0d944a581ef083e0b741738691155a131433c856b1612185c58140c58a4a14344d68af50b36250a048cb0d15b201ac04580c315821b041b2871310161fbc062865f0f2a0a3c7e080910ca615545948a3d05fa3e9c20e817f010a0afa061c65f0f2a252c36b83db07f5022e0358ad9161a0e440458b0f018627941cb83a915962b0438a86d70f2a4312061cb0d15b201ac0458b0f072202ae2b980918f2a4372045c39106ca1dec1d883ab073227945608acb011626b40488a3d06de036411c80e506522bb434d82b30716226450187a9015502461c883650c4a2c0c36d8245065e039457682b31132226c3d490bd01222ab40618a03015703dc0f0812081230fbc171842703c20e1c501408b86e2036c81f80d901ae2c0a035cb0d15b20244560808b06e202ac541806b072240fc58180df161e0ec44f280db1e9e035a06fc371072240fc581835701af189451e406b81562a0c0488ac101160dc4586806b06ae0f6c51e903f0c4a2c0a035c0ab15062c340488ac100d6224c42d8ad915fa1dfc58787a10d763f041e083d9159627942ac83068157022c5868091158201ac44d90bd1126216c3f68891102a2b6457e877f0156035c58787a11f82037c4f283c315960fb484b40df83e21564198842505d20a6c3248a3d02fe0ae458140d78156239c4f281f101ad02ae1d783ad161e239c4f2408b811628f457e8ad9135a07dc586852b01222b04035889b217a22643d4877f06ca0bbc05540c386e6030c58783b113c902ae2138335216d022e57e8ad9135a07dc5868091158201ac44d90bd11321ea43bf836f011608e454180ab01af0bb419840ab86ca0e441d783ad01f62c3c4f28a030dae03dc090832a81170244560836f15fa2b644d681f7161a14ac035889b217a22643d4877f06ca022c1c88327065202ac36e8b0f0f422bb42ab8a0b21ca3d9a045c4230662218c1f782dd0246)) (q (ReplayFast.packedGroup 6 0x167e7df8e7f045e1aa42498f288ab31bcc55741d38ab2074a2cdcd1b1ab2366c2c2c11924bd03b684884f501d914ce2f58625139e1374299457f838e37422b9c2a105463e62249c0af02ba0c5c93a4427a25a41a21f7c9d1215213b41f789288843109c21081191ce50bbe15083ce800b112c29e807b0c6a124c3f4814510fe20a4302920108c219a400284f10ea20bba2b7c0930cdd104e14783e0845f08bc08d841287430e2438e83a084cf0c343578267125115ae27385028ab704ec3224559853e353a05bc4e7016d155e7c080f31fb9154639482de8a931bcc6a6453f84d624da1c7c34d071d0a2e138917a82f705ac145817a8a6f10e439f81ef0bb61e84374914a87c7120c02a847307c60fd2297c31709ea29aa1a9c72d06a5149649a91db1105048e2f881228a1b1cac39690028a1315444234507852e450a27ec4d10aed138639789571d85137e29e8d3289371e54947449785264342247c6f31b390bb6176878288eb44c485a906b20764712234c5f122fd0eb6237927f07590fa6397844b0a7a0ae43d28829108e0fa2229c2c7088711e445a4431838e0614109442582561092216c03b09060fd43c280550bee332c2774429a4f2183434e845c884f046c2104425832a085a211c49503dd10867a28cbb022a3a7220fc02f22011076255883521210d161a383451621106e6328cd9022e3242209c1191cfd104634c8e66881f17c461e44078be24752013c05509aa13440f4802686a30d445094405807623cc34e8268838b1a7c986414b838a0e140a5405987ea1e148349035078a08ec02c4403a42646e21fdc61104be3e121fbc57122d10fc652a8972801705cc00543efa0de17a21f6c5e122e50cce01d80550906448c8ec833311390fae09d826287d30c3c284856487bf1f642b243dd82560c8a1edc785078a0fd2184c3090ec21c6425043b1909222ca05fc0bf07610f660a19078829706140a543b78aee082c2be43a18742420c04184a0876b0ed41db81551d4d096624a8258860b16f4182427f894609fa1e6c4ad14f103fe10080fe849740ec125430f89460c3a131c6ed04c50f1e23d83c687830f040ee43cba4822bfa12ec80d04b90f263318ec6878f00ac55343c5889a28421e1c6cf24f50f068a8930e8773082403a43b7876a058c0aa8e6882f30edc0bc81651a590ede6c18ef502c640321dacd8f1a2a057c696406b80d60ed48799280876b2bf457d876d15f1092e85a906b04950ece25988fc8763264c8fb8a84874f27b469b81551ce109de25f8055074e00e4039889d0462043413b43af8e9e25cc0a443ad89b2009a1d5c94f12be149446343a994c243cc592877115bd0e9e376847487330e643d88acc87330e641d5839f158d0e6655d839915790e9652c8a25073e28821d0c71f07110e767da86f31ff10e6e3be83991f810e561ca8a28872f3e9c18b8dbe872b293c3b88a50871720dc278858e870f00bc7434109822e14c2059c037021202ca1c1cac31b050df66958e03052e380202cc483224640d402c904e83ef16f40fb437982f2494482c917886eb05e40b18dd886e7138426f8696837f1bcc4f340df865e1b742fb924880170c5c06f81bf00161eea1b8c155074237021b6c033062e048c3ea80cc86d31bcc1b4436b88f203e21b4c4f515e50496252853d02c604921b2c1b922390d8e49e894886c30434283435d83961d7a1acc47925d10d5e464893486a716ec6294351a376461a19ad2af1f4d0cc60b18c6c865309f449b43238646065458a432784b6185218cc53d1a510c4e3968fbe861f14f4850430d8c7e47d2183c4d70a010c16271853684a71bdc378825285f71bcc4a442efa48606cc2d342e990e621243978ec302ee4af2171c6db24b90b860c191aa81ef130407b42df8e5e3f020e7c353069a073c2d642cd859a3ed420d8fa6829f041c0a742d98e5e0104479845909ba17ac8a4817a85a713740f642d1862e138c08b8000859b105c98442b980fe47fa159c385029d09662cf8258854b49bc73642918be21e72114c53f25cd003e007848f0b5608a2145c84b0fa60002144c2a1053e34fa141c2ab14e109fe0bc881084db0e441c6839a84bf097c308400b8fa6002a134d17511ad099e31e84a084c71b6488b40cf8d8649ec3ac81dd0f96422497840cb8196033c56f851115b9033e293851715b5032e56a8ad30a262b42000c0cf0002032a12ec40d0c761e4212dc26304ce009a12cd13d263a1d9212bc02f02aa022212ac44b0a764572073c54101cd01a63ac806903b9091e02982688487129c8ea423d8bba1a4211cc4b7090211bc967846c846f14ec9004233a2e61162117cf63022a3ac2116d12712e508ae1ef90dc844f029404b8e24844b029404b8dbe843b196c34840ff880a03fc4f84211867e0d3c14542058a0a042c2d44203838e16a20fbc53b0372276a0dfc033037d07ce24d849683e3104416941ef833a15fa0f6c4a3143d07ae2e68a1883d3015452941e3894626720f0c48703e505b6017816c83bf05545ed41dd890e2a7202cc4bf00b1076e2038788838311e48fe41bf853a08aa0dac02f21b5068e251893282ff4c2c834417b8946467a0b6c2a322050516225906082830c4c4574123852208b2090c70f2185047e209905e821f0cf483940fb8332023207cd1a923b624d207bc54b13f5) (ReplayFast.packedGroup 6 0x91e83885fd1ad9037e056907124c613ea056c0ad048e037c1bf8fc51e6e386404f82c705ba32bc3028663237e00d4963815107ca0b5423c848708522aa21bfc0ad048e037c16e86631a0236646c7809f0c0a11e461683ef097e4b7a06fc0df0c92023c7f4837f013e37cc6dc85851bd10dfe641835b890e05fa06fc37f1b1a33f46a0809f0bb230a493189cd090e1d646c88a730cb61a242238d97254606742db80df06b50dfe331837f19fe33c423c86050a1a195460c450d99fe11e493183e309ea340a1bfc663013e0dfc6a18c1f0c0a498c23c8d47097f13d41f1437f813e308c2ec82c706fe11dc23c838114e6345c6cd87590cb614321bfc605058e12b4944882f106222143d187c70cde494c3a881b325321814331875907c617ac2c68689239e454a123c0ad048e0dfc7e284bf1bea3d7c2298f68897f386404f82c7097e33842218cd4897f46fc963815107ca110c7ec43e59d5e3c1496880af0f8a407a1bfcd011b4a36642298d8e848f091c3248d64848f02b41f28fe905ba198c020906922d247bc0a881a51d8212fc16a82470cf237aa123c66303ba121c3ac9263077e49e411d823506fe01d41238df3079237da25fc4bf0cf230ec6fc84651bd119e604f82c71922110c64544bf8cc60774243875924c613741df85eb24f20dfc6dc8de906da37ba1bfc2c7097e39e41bf8f60897f46dc22184f51ed90f9605683e51a9233d42298d4287cb02b41f284bf0b0e14cc60c8cff19e219561d1804d0056046413987ae897f45842ec82dd0cc60774243875925a213947a08a730e02018434884bf08f22dc468b8cff1b3642a416387390a1b111c468815106fe34ba25fc6630eb249e4243860507c62bdc5828513097e33fc16388b487cb1814331850d0bb20b74243875907ca29cc93c84790d2207bc68b8d851aae0b0c4d5838314d914362868533183211946824533813e0b1c61884431855143667b8493813e30821f2c5d905ba121c3ac8a7324f21a440f782c3135629fa056c0ad07ca124c8cd8fac89271a346bc43e5815a0f948cd8fe91e5d0f966b0868d01590f8e0ee84870eb20efc54f43a587c635aa056c3a5015a14341f28fad10d614cc66690131eae38e47538f9b0096046423f86611f2609c477d8493201914ce435853287cb0f943298ff087cb00d43318653214a3fe480081dd090e10a41f2465390d618fe24384048a1b35e46808da51b32363c6d191b9105e20b444288590b8a1a3c6d440ad874a02b4286863f0c933fa4799463f9fd23cbc43586251e7518f623e8c828a1b14346b245c984e217c403287b30c61171631a85950126265a286c50d1ac1161e23e8479185514366b686350d1e308c6b58a971ae10c7661a84651abd02b61d2805d015a1f3443384fb237e06948f891510cc607742438759077e15c42ba92791e664544286860508f20c72286d1511e690c760e88b0715e22bdc5008587063a3db439585c489f7198c243875924f213ec6c68d411aea36442ec868f2546365c3a985b70de62be45908b270c421d84526827d0b2d13ee331875924f207741df848709f6350c98b8d4689f7017405687cd10ce1f242ec84fb08f2359a27dc6630eb249e40ee83bf090e18145788af70dca3e1c34792a3160a144c25f85c919fe2db42e186f5116a0b2416584fb066d0e961d2850d1ad23f14299886b1f5914ce7ec8caf08ca3dfa286c66307de020425c81dd0eb21a7436c85da87df4b446a243a5a4c6468c23b84b90a82198c286876b0d2214cc04080411fd241a48b4886b246e12848f7815b05fa0b8c82e924f08ba15d41f78f5519123d3479186f304e20e921f7c625192201341f746259906119478f4533a34611dc6b285410b9612e43128d490a66350a312c76b0b9612e42a086230ea235b431a8533079a30aa311c5cb0972150494c85a3039241ec282841f01b6136a299c6350c0a1bcc2fe8623183233c41d183cd023220bc41687510f46210c2d1862b0c5e13c429946238c0a18d4944882f105a308c68787a310860f3408c862b0c5e1d4495485328c37119467b45fd984611946a7450d8a1a3fa42fe8f5d0d1e3d0a2fecf2f10d61a3c7968c9508ca3dca286cd710d1e358225fcf631b3a454481044339f4e14347da43e38ea635c20b4cd8302d234521b9cd531ae509de153827d067a0cec21992c483d30dcc4584027897e24e430480550906227401d808120da23cc131802701ee422495282768213138c084417b89c60c5c08b817a80173e748078eab03d2002a1c3d1d907ea1e1497885f502050e0e8d6832f09d249221adcd551b1a0e0c68a41e980620e1a081c483007607a42fe835b02060cf430783e28bfb0154239846f232e12642fe4617834a45a20f4d27f23f207a2308cddd0de6379a089c8b1022517f619e892c878b120c83683c511e517a602280dd08ad16ae0b181750b5631b22edc13b09de191426984a087ab0f5415f436d815e0db22eac5d50236046474045d59d6604547b244d9a37a4a6c26c45cd8bfe22022d5c42b18bd0ab60ce82ad0e8a2c044a081012595167e3028caa882b0b6c1a581372319083e20a820e8a470c5c4c5441f833a1e9a066c589139d031e151841e806702bc019831702ba220c3f387d3019a148c06343ef8b3e3b0205bc0f7016e0fba171c32f09d20b8a2d3c2710925))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1716620840d1c4514461b68c3d015238021b6c6630a22171471291bf23e22fbc0ee875902a206946ee8dc509ba17ac1b68e308b8b198c288804103b2167413791bf23e2040c5f79263090e07743ac8151034a0b8c26e85eb07f6178c23c85c48bc7370c717836d1bb517163028403157e3ef418b8dc88b3b07648df91f10206498c0a88dd71c46049c714451183b2381c8df91f10206498c0a88dd31c0a049c704450d8142027465d431185060c4405084fb813a329a188c35b06210a0e8cd828285e7045c18b898085070a0c6ff82f309f6311c723818d08ca38da27dcdff05e6063461f811b24be3852179c1e51c2d0a0e14182f2874b027466c42f3a46e07640ab8133031a0b8c179838d1fa232b42328fc2871b027464e42f385e60e341cfc09d19650e3604e8ca90be2198c62c8cab022e0c5c302899924f2266a179c09d192d0a0e0f2803505063ee4838905b23de46fc0ec9263090e07743ac8383031207441fb85750b2e0e3417f82f3073207e44c489f9073e27da0f2c4fb006a416c8f781d924c6121c0ee875903a20fdc1df868f05fe40ec06581f903ca0e944ff4019803235a225fc6f300f105a625b847125ea004c930408b88f2181425f407988f216742c34019815a022c00c816918321434346801902d2306403c850d815233ea03cc16900f2340c68280190cc614341bb8cfc8a1b306431a83cd0ea61a3c683407982d2006460c8cff023607643378d050b9612e42a086351832198c67e8605079a1d4494c85a30216141435686b10c8a1834250807911950dde25b84812282011c11c92610bea1344281834f0c1e491a0f3c09d184905a60f3801999f2006430d89cd0032198c2fe80190b8a178a00cc66322ce143400c91671b1a198c302827d00720764243914117de498c37e8075209a49e46cd801b037224b4347833b14aa36843b3875314110066931916704fa00e40ec8663090e45848a08bef03ba1bf403a904d0bce49e41df801b125a0cec13b837701622954347876700320e942b8847902d227121d2c0cb03f207945038517140900661d28018811702b4288808b0d0a33ec0548c188d0b0274324c0a11849022e346808a881b046c92f408b881a33dc6828cff1832046c3248d030b721a14331827108fe17c40ec848125fa08e4099808b131a0794180899e8d0b30642328cfc8c933064232866f19f91036324840d0d0a02746188c210be2076433192fd047204cc60d81170d1e30bc3318c3510fa1bcc3a989c320762702045c985134e26940e2808a8d27268c8eb89848d171a3c32a4685881a19be24091a2881b1034324c09d1855103634786490cf219ba0a7c40d029d19e623c847f185119be7f6866f1852364c6cb811b06ff00b41bf466f813a19566188c35135e17c4379859c8c930274610461b814235da2fec4b7090a13242eb86908bc702846ba45c588be198c24381dd0eb2498c1df927908be46dc0508f868a1b33f4302850c8b4b172c56b459d905e1e8c8a945118a22359a2c3c47925111446288866307b63592288c4790c0a117c331926307c613d46b544d98c0a11e453f44bda62e3562241c06b0752032c288877d0eee2c721fbc3f711e511ce05785251e7111ae04f8d3c887710ec2d243f58bb2111c08f81db04250576057815d0b3a46ec44140d180de49fc0684191896e02045b280410472120493086d90dda49fc272810d0a06172c25e86571d8a178c0308691252642a48f4875b0e72064494c912715621c043d043878232169a081d27b17de0fd43c287cb0bc2040c97842fb9aea027c61440df80aa00d4040878509060e1c2fa823b048240dc26c8472815b198c05680df0b0e0bec6fa8d450102055c01e8f47011a027c646805524f6121422480d10c310bee33191fb032630b4680809f1af2064c6cc91fb185a11fc25b8239008a12043479261070249fc6d4930325ea0bec2354587815a4bf406f450f964e257c184436786ce35f2249c4931aa112f625e8eb681bf02b433180df0a1e161c2cac06107d5161e05680df0a1e198c6808d45013e30b42b7d2d1019d143e0c6866309024bfc8d18cf5019e091e04f8c1e81bf02b4331806101be0fac12343ad810212dc01a8055090a4b1c1d644fb806a49cc17e8ee487d72d9411c804124c20f9634e83ea848f02b406f8d791a8a34646cc8663047212041c0868f1b46033c43e8da90ea630b4379847f02324a0c58640df81be063625b804115c245a206fd2ff1a7a1a3c6a68d431a16198c11c84810d1a468c06f8d4710fa307c099875308fe04644d640dfa2ce0f0a056c0ad01be091c79b907119ea35046a184b5058e013c3028479135e20bc41888850f8e19bc92987510366063494c83651a8d091e06f80ad07ca091a21dc11f0b450f968388cf920e2027c5f78c2281bf02b406f83e51a8a055c7a343ef88f2013c4d7882d10b220bc4428605096a1d4c2b7859487cb037c0568247832635a206fc0ad01be41c43468d6081bf02b48388d3b015a41c41238d93032e17646ba843b19fa2dac6c6806101be23b4275879f113e19b46148477038a3554025868f236214040168d970a1e0dfe37985c8848f02b403080df0bb241c41238d0516ae3064336861a848f41c42c38605120a20bc416888510b2091c2ec90710f3e19b45b18b7b16e22ddc34785c516fd) (ReplayFast.packedGroup 6 0xb219ac4b50b0e13d493442038d1a080c00c431d8a7621c443b8837109a163c28581ec84b31bcc2474203808a122c101848124c20e0422c91730bc205a2101c25904050bde19a862c851b14ec84881d7105236cc251814484b33fb403e867904b20a3429d82f704e21a3c18e86f303ae364c2f8848fa0c618b217bcc311852128c900428d985e36442328daa84b33fb433185d309721a3c981848f04e20c7437985bb149a257c83f828d05ee2c84557866701262c9c503825914b50c766d9831d1b2d123e33c86551851122e022812b23f64b4424381dd25b2105c30c868f04d24a8c1df834d00360fbe28c81410aa6290a016c68d00590ece6cb93171b5d00b6019802c86d714ec0eb428b9b2e438c6d7414fa45a053c2d4402d8032080c034807d0cc60dac25b848104721a3c1c084c910fa16bc0b485ff13aa00b423f8c1b186230d461784e3094618d4032c6f30e521d4c4ba8a1a805b0ecc025802d1b5636cc2478a62805b09c401685f1051621a443788730f6a18b403281191a410ece61a9277185d0dae33c8fed06d630a46c98d15212a04642e486f30d1e365a1b5cfed0cf2161c41887b50d1609c423283c71a39080e34682028693161c188c4f5105a210c94342039ab60c44610820300fa11fc1a48d55008a0dac26e9260869318d4251807d07e6438c1a442039a1a138c1888c211ab601f423f82031aaa0dae25b86350946198c24082390d1e0e04264887d1abe356477b85af129a1ca450d42038c6a128c03e83f3079a438c29c853d0ea2166c69285d30972080a1a4c53d1ab210ac6924335926207b2188cd5b078618d425184b500fa3554027847904aa4b446ac430b896a01f422588350b0d0ab682c826d8ace122c2b042238de6088a096c09b198100ce019812d0aaa02b404b826c853b209c2c38f3284db2fbc641412d80660a742ec89cb113e196c331889f0bb2272c3cf92fd20fa150c2808bef050e065c27588e522b624ec44b86910f2629d43cb849b147e0b0c0968335148209b214ec555015a176444f8bef25fa272c83e85eb0cb614e4347809705221bcc03c8caa852333b466984a707e509162db83b28067155405680970aaa02b401982450513026c65342458d1a00cc1228555015a468497f809719660a842f8824310e2209c2c38caa848b155489080ac81f3025c64d40c7812e327c1f78ca480cf129c06340338aaa02b403380f900661554056815d81363cba070c09b1e864c5c7a440338cc617642438a730066067412240339a5607743ed9263077e198c3ac9279090e176401d815d0cba196c34484d911a2056c070809b1f4e3b9c74d80331fe5057669584870fb6198c3ac92790586136404d8fa881f303e4331815d033a17642438a73048b29d422340f981f2057412285d90eb2196c46842458fb6498c04d8e831f123b3c1b58f8c81f30b0c07c415d81363c8207cc92b0786198c243875924f2136404d8f8880cf091403380f90d1a1554056806102ba0f0c01d8663090e1d640ee926304d217ac93c83bf0bca02ec04884a7054223ac024879d1e6505762a3814b082d03e603382450aaa02b43468311078603e473a8e7f1cee0a7415640f9878600ec33184870eb2077493182690bd649e41df85e5012223ac02480bb05123b2c25381730f3a3d3205dcf59262e3db2033c2450aaa02b40ae868d00c20f0c03380bb1cee39fc02784a705420a4205dcec102aa3b2c7ac926308f203e47b64067833a10dc1e1803b00ce1764243875903ba498c20b8941042643f47f582690bd607141a4840b020202ec24c83e106160a3c0248511834e0fde75483c91d71069e253879d1d1d019e0ce8437078600ec33181550bb2121c3ac894121fa1a3c7f5826924f2071489880bb0932179403389c482bb09140308555015a05740d38663090e1d640ee81030706498c93c83bf0d1a3b0428881551d960fdc7df45119cee4c5c73e43f782c23b2c18b8f6d006627620aec7db0bb2198c243875903ba498c141868f254613741df857502a214643468207082e165c1a4876109063f04088815d1d7a0f24756415d80623b2c78d815d205d0ab625385f1142d09160308555015a0fdc12285470622052c2ec82ad082f00ec24382690d4a1cf2122c245086e06742ec82ad128243f410987db0076121c3ac92630d1e3fac13483fb038a40ec32684990bca02ec1a48067138a055474383c91d110fde331803b090e1d640ee810324c60fec7918f2706db0efc98b4311830e0a0a122c24505071764243875914e61a3c22390c30d564bda122c7db0bb2198c01d84870eb20774931868f254613942ba85010d1a14641348597040e1a943b0873d09060d247d283c91f3d07e615192b081bf02b403880188197043428140718506037c70b80710196037c0548c3e819721ac06f8e1080e3198c43581d901be0644949803f237e49cc931848703ba1d641fb83bf047601c403a8051254e030c06586630b3a105c70940df8142037c43584fa81bf02844358fab252621ac7d390710cc6076406f803f010246fc93991f124c6121c0ee8759048a0efc1fb8575047608d4038807500a224b495380c30676032c84181f907310a0e141831106da144471280a9188d144633181d906da064414385110b8a09bc0ec80a920e245a461b8133034a045c62182e30a45)) (q (ReplayFast.packedGroup 6 0xca434785fb2076104409d83bf22aa4b8c20483b30e8e0f9c1dc848284cf155433185d325a20e043478481186a092c614815d8b761bcc302834e81931554023866301920ddc0ae81b5985e30c4614853b09460fca0aec0470cc60ddc2148061090e1d640ee86fd0d1e17ec2fa903b082204ec1df801b11460ecc3a580e18ec2176c26284828193155433185d325a20e046188c270d1e12043978c350e9630a421485bb0c0a2c8a063c1bd06a102ee0de8967061d00ce251872f02ee1594423884b0f4a1f4c00680c8801f031c007803302ba02ec070809b0d1a44da070c663019e1d6493c80e082d312941bc40e18cc6033c0ee83bf090e1a3407040bb85de0c2c05d81b504ce025c6488c8f054243440b48c5481770f0c243875903ba00ec1fd85eb077e129405d86350542193c14e88708617198c7b48635094e0a842f8864f189221c41ed88270b0e3d5a177c6631e4a3ca479384a50c6a14ec1858f23019e464a0aec00f1a75031e063800f006605748d042eb937e1322133c097191106d62c3882910e6025c64882a10be2090a0aec15d036a1d642f584870972198c34683db099201a42cb92790ba243d4981824704ce3d647ae82a10de61ca45858b2d152a188417e8a5884cf161c03c88290de621cc7b982a10485091e7ab84bf1ed506d63ac85eb090e12e433183db09923c8c2e880790de63cb2063c00f0066006469c80c71a7a0b1c137824716b22d6c25c86630eb217ac0da86890be6478c6a686f300f23504216927b04ce488c3e58900836b35241e184431a81031e0638c1f036a1a346a441b584e211fc2f882590d1e3532063c4b90cc6121c1ed8759099235042f585d10a9201e2016c5871fe5003e019802d036a003c04d80c684cb04342b540c7806600b40da800f018e083604b8ca682d301141d840c7801e031c331856f090e1d640ee803b0aba0fec36c86890df63ed42dd81690ea60bbc7d44169a6023fca063c0c701274004331856f090e1d640ee803b07f60db47f8406f813e30ba007c493003201bc143800f013e0a1c007866313de35ec23f853b0b62024c2ee8fb503ae1d4c6ba8481047221f451e409388fe198c51984811aea257430280931496099450a400f8cc630bc612853b0b620b1c137800f186208342ee8c350ea60cd46148481047205a427885cc841b30bc3318a150d121ae461a875314a1003e13784b500fa128c14a85f104c2000e001800e80df198c2b78d650cc615bc243875924f207741df84bd003200ec2ae82eb0bba0ecc44785f30db2195c97b84c500de04ac245406f807604ec277876109a6128400d86ff041a01ba175c6d909921a2481d865d09321464095813109de13546ef89c905aa0baa2aec56f03ba0efc3ac848700d204ac03a9087047a146225ecd751f0e46da249c4930cc615bc243875903ba0efc6aa866324f212f2186c53d14261f642ae41b5a5a200b40da830d0ac3025c1f6c09b25a2329a186d2d1050e0fb4249830d013e4b4414383ed0ba6124c18689ef08fe0e546ba84810d12143e51985bb1f690e5623f85870c0a20bc3d186890c5e1bcc7da430d89724b442e98c25058e09bc3448c350b761bcc5268903142a1b2c45c830d0f160e521f6c3ed013e4b4424983ed1afa119418e8d7487db4b446128c31058e110c614831d89020e020dac0330032031e04b809b197900b601680610066031c0da42f799a2334c17b8cce81f324c431640c787da0c7434680f9018e1a3c287451b906622cc3c0450f812e4c0c02286630a1e131c22b845909da45cc2cb85e10ec21d1c0b4829119a2333c37987290ea62cba287c6630a1611642648597096e1d841488ccf0b764912285c6630902130c1488ccf0b761bcc3a9850e818f03e4022868f2606031c22c85eb0a13117c03c86f304b7025c14840c78d1e11dc26380c708be198c302850b010602d404b82910b761bcc590825b0c250a46675853b052103e6215868d0ba60e0434784770902142407c80310ace025c2d5851b19a1142628585088a3718d415090d48a1700c425285870c0a20a441787b90f46025c19880890542088c6764509894a12d404b8ca1000a31aa245c60508f246dc582851b1351119e78b902f0a7a0fca1f6c31d09350ec625b848124c211641f692f4863b1a3424541b58a16080c34681b485df14ec19a41b585de11dc3478381076211dc25a866308f211fc0da84b70472132427885af08ce14246328c6305421d4c18e801e8a1312940ba84e31d96339c29d87530a1245e2233cc6925c233b20dac1b50acd0ec623f9111238e315c64f85bb0de61ca40ba875303c60ec43c042ef8cc6119c24082390d1e0e0443e81690bfe27542b08097094a166c15085f123aa21d443d88410f8218ac37982ee8b3733b493b8ce68ac344443798b0d012e1d4c64f44678d1e119c2cd85610ace025c0daccd1036a317a2cdc0c701f1119e2e9838108ce158404b8cd10b563b2c62f4567812e334a0dac635054206d22b0c5870c0a20a441787b910e61e8c04b82ef04460f3c00f8c6485df31a41778cec88cf198c233860501f1119e88886f30b760d3c36589d516461ca48e3434f9642183430986b10d3a0d3c0a184671361150e0ba83568a4711fc23c8ccc8a17080c24dc097195d123e04b8cdf24ee3392101c68d00d100b603080330406) (ReplayFast.packedGroup 6 0x52e447903b139d04de01280fd0cc60ddc04a868f04b6131c04b85bb0aaa041204ac0470aaa198c1bb84a5096a121c3ac81dd04fa27344db904d0dfa1a3c03a85fb0bea40ec26e813b08220efc00d8049114604443b087470e7a176c09b824906060c5417a84c5058a1d0424183a7029645e4423884b0f861f4c04a8001037a39c20a5c467203504de14782a7098a1a3c2418e991f8200bc868896b205d03f62aa86630ba612e4968868d070209543478477029e03f409b414389c6317a09bc24b012e11dc2aa84b500b616ec082c6630de6167c1a740fd8aaa12d415390dd035e077c04b805b115a32ca07ac0970a120bda078c5bb0751016e2528ced19a6001463f40258296009407a805b0936273c2ec8197112e4394078866d11ca456c9108437071e317207ac14b054e016c4e7849b01e317640cb868f1469016e0a584eb093500960a5805b01ea041424d85f90bf6011c2ec8025026e4844347814301e210dc1808bb881e31764078819d128242cc10988cf01f9050e15380f0826f00942ec866306ee17e4023844d077e1a3c7f5888f093204dc0a180fd029a09ec49b80f0804b17642fc866306ee009411882350432053449b8303030a1a3c45c8a35040e26c428084d701b60eda0c2c66324f211341df868f14e6223c09b8207040205240aa89c4829b474420a40f5829603d4082c09718b103d60a5868f0d1a273c24d85d922c213940788437063e088490b894081e3025c65b8cb302da32a202dc14b0d1a0e04347848100b6113424d84db0c46107c387888a80b70e04240868f0d1a12e42e980470cc6273c447805b1d2645843118541030a0fd40ce857501e209348ce825081e30bf417f824f06560cec52d89231d31016e4e7838109021a3c346814b008e198c02d849b0c4615040c283f5049a09440ce919c80b71a3c1c089cf111e120434685d30296011c15382fd05fe053412786dd05ea0cac10a8217067e0cf4082894500b603d449180f0829b198c25c85d3029e05544e78449030a06bc0a641858436008c25c91610c4613942a086e9251a128209bc6630a32176409d85230ec2123a07ec0fd026d052e02386630ade4b442438759139a05740a586fd00a601242f5827d00ea41340c2824922660ca416283f708863a3a0c2c28f0a21052e13e848700ea044402386fd00a601240ee84dd0cc615bc3ac85fb0bd63d04968904d136e05744e6821f02960a9c21b832904920b1416d831508121d040aa80010fae208c0bc8635094e192c3918f8308863f120a5c047043e0cac124828f029605e67e383c90aad052e3478065894e01940b68fbd07923eda032c79d1f9500ce0078065006627346b080e5813e308a032c0330032198c072806502960ddc6ba8d931b2218d429d85b105f6128c24381dd025613748be84e107ba360a0a5d2d101ca00640198065063a0bea032c66308be019411b8065036902ee1ee801d0e0d019621592d106ce019425180bb07e5039601980190aaa011c25a8663051a05e4145837716d2364c6c88b6b094618d417d84870eb207747a085fb09de134c14e81850296070c072429d9a2a138c2aa83b51a5a45e40de896682f300cc0bc428d806600642aa866302f20a2c1bb8d751b2634546c88d83094618d4271853b0b621382145c66325a20bec12ac047090208e4930914109fe17ec27741798032198c22f8179036a08de6be8dab08f2181427a83e30a6506d6027807d0946114c6bd8479046d05e62e984b925a20d9c23c804f003201f4251863500ca48040bc8539079a071c73d41798032128c027807d240202ee04f831880cb14cc61240338d1a018400c85550066019415384371626317434787150e8e1a6434f86d513a1019600c80330aaa12d403e866300ca06d41bb8d911b26360c29d85b1094618d439780bb030205e42ee93030e96365c3a986f312e2146a0bccd930032360c3978d910aaa198c3fb868f0e96365c3b38f7c8177128c6c185551a5a05e405d41b58aaa174c1c0868f09024c0c3a58d971b2616ec33e406580320194019807d08f606d414e8dab0a7616c414692e913b6177421f8d350366060410941b5803200cc21580c98b0e20a46b6844b096a128c31a82b91a4d0196019815d0cc601946188377019230a20aec48704fa43b2064c4a30192057429d83f282bb2ddc61784870281032631a84a3009e12d403e847907e6095426f406588564b441c08c1d1862120429e84a307e630a2019c66301920174019815d06ee19e417782a700fa198c2518635053a364468a85b1018e138c69681850d1e092c145832500c905760198437054e032402e85550cc6174c1c084310d1e120412581b51b2605746d941b5894606d468a8d2d1b2e138c2dd8729061906d6251858707e6110c418853d058a1ed4684893704d60f1a019c0c900ba198c0da83770cf200cc177cdab1a3a364c08c83488067017425a807d0c6a0a746c88d151b06425429d84e3023200ca14ec635094601f48718d6a836b03242aa80470cc6174c25c83810d1e12043a58429036a3efc6c98db304cf181439685bb164506d6331814f0096359431a84b500fa06d46b1414f838e15340a741b58e5e128c2aa8627035e0fa455a89ea8193155433180c9054e099c1bb81b5008e198c1bb8429086e0a9c03084870eb2077413e86fd04ee))) (q (q (ReplayFast.packedGroup 6 0x9479d4179806602740308033015a055c4358555004a198c1f5817908ca3cca0bcc0251e3d05668d6832f0dba49720a3d0a92281010e019809d027100e69898fc0806700e44358033184603d4030886b0032010c012827d22ce1d640ee84870dfa0fec03a89b7209a17d402880dd01c609241538159025e0d343518389028d04be097854f114904e60128d3a8123112c03e81b90ff100e6019803902ae024461140c9897228344b140918d1a055c02280c903ba121c33183db0eb20fec0308555004a45cc35285e5012209e409c81791ac904e60c58385114a04e49828a7282f335b416081d309b1032633183db0d1a03246b241598aaa00940d681591aca0416302847913c100e60198157003100ce019810510d600e461140ab84aa0dda01cc0250cc615548b3827d007221ac3ac84870bf60fec37e8075209a179c00d892d04ee06c405589c4820b21ac00c4033806604140308c23233641a41558555004a198c1f58179192e31642de81c11052161c668817b198907063e881ff195105e66488625191104162aa8202818f06e429d81c08067006406f8caf005b48ec31f402583b200b4012866302f207640078193043204142aa80330082165498d809f1f5e14ec2d880c71cca3a6c0de895c818f031c08c8ecf24be3b9a10cc02d03b2009411082190cc607640078193020a15540208595263631b462c87eb195508860198cb1043300b40ec835b001d066632e875882f307640bc4025811e00920bcc17910d600920bcc02d03b2466c007410583b202b40428024810f026c7fa402d810e07641108085015a064c016803300824c6c0cc85550cc616540bc8219013e04147fa4219813e401a0ccc22110d6021c7c98fbf00824c6c0ec8085015a15540c9802d0066198c2ca868f02f2012c7e3847b1fca0dac75c8fa3070e3c4a0bcccd118f6339c3f58c648287066491a4087844241a4147916902a2010498d8f9303b202140568555032600b401986630b2a021c0a1809f047e3e9a0a1c4a314d2050c1f98cb8810f198c110819303b2021405685550b2a45a40a8804126363e4c016803310d6021c347847f0431021e2518a6907e632aa00fc087003d041675087eb1ddd00b601682210cc6064c1d6927322a200cc3ac83c1090e01a411d8053043e05e403a402d83b2088404280ad24e646fc01a80fb22a2064c33183ad0ca6128c31a828f02a200cc331875903ba121c03485eb0bf608ec26e813b1e820ee4380874d00ea081c348864f0f4221c443b8751104e20e4426828122f200b2003c1bd16ea46a40039170806707649688221010a02b408285d30d1a1a2412582c7013e198c02090690cba0b5465b845d111e00ca125c1d90442021405681050d1a49ac7d386891f6a1cb42dd838108ee4b44653824b09c604640bb826d049b212c41d8a4484974b44110810507021a34653808f03263a0c2408271072a3a6a0e1c4e314261f641364105a5a204140e1809f196508de25192250e5e44a20e1c1d904420214056838125a2070c0c98f9322d212040a8809f02870b1c0a184431989050e03e92250e5e21c443b8827109a050c29e858718e5050e251908b02861592082c22125a204142e9838108ee070c7c9819303b2021405685550cc608dc83b886b051e3e9c2ca823f1f6108de0c981d9010a02b411b8fa70aaa198c2ca9069051e08fc7c78ea10b0a3fd211fc63509461cbc328887110ea209c3e985871d36284c77342378d1e08da0e1c1930ba6071c2a6818303864bca11bc1d9010a02b42aa874b0326198c0208595085208dc7df8fc704ce3f9211bd16902a2086602581d9010a02b410c85f108ca09c412c8fca843318d433081d9010a02b425a807d1ef23dec10c8ecc820b0884968810510d6329a082c22125a2076404280ad0aaa23d483491690d1e08ac65982210d1e0e040c985d303b20214056855525a2198c2ca8c97196e17c439485bb020a40ec58f422f8c6a19aa110c1d90049086e02792008433128c1f4420d88f2100a100c44b083900ae0159202821316f408441ff82ee0b420efc22f083506d601c8474835f01742104185895643aa001c4890005009e8b7802681eb1a8407a41539cc2020c0aa90ff0102054c69981b919e5053636f8252826f13a452e40f189460ba2049c4a31d0900ce2dd8558804b003c019802501261584078866305aa026c331806101ea083400ec377008e121c3ac81dd0e0e2fbc0958f41077e007403a870107ba08fc11d8519125e03a42ee81ff08661d2c53289f48127158404980f1939a016a049c05b0cc60ddc243875903ba3d042fd85f509ba0efc38080f10126026c2528e8b02ea3ea48d98fae8127026c04940f18cc61d6493c85eb090e176403086910a6e026c0788479012903c67d38ff51d3618d449392da812b46dc03c860525c9016e04b8288804b00cc0078061004a0254347868d2606016c0ae809701e103d634c869f0d3613b44e840f18cc60ddc02380f5098e198c1bb8291008e03c494285bb0de6142c07ec605164103c62aa8663054e1d2c26182ff01e2248c184405b82ba174c34683810d1e11dc2409303096a025c215805b0b7603f4379833113d22a340ca9147196503f62dd8555054e437433e8cb2812b1a34331802501fa1a3c0a58095008e0ddc09b80f5a282115c2f584dd01e9) (ReplayFast.packedGroup 6 0x5ac04a912f242a190407b84c10a822fb48ee81cf026e497426d818b0d06222a04ac02702d641c405b816b0322009c0cf861703a204cc04a81ad037206ac2eb82cd088a260a0d6c09d197d06ae2dc81b9130d067e0b591dd004d0646013816b09762d120c5c1a52526474c2be416b816e02640f38027016e02640078d7f09762d8c8978bed03ba121c2c484c8816f009c0078687016e02040b5854124c621ac0ab923723ba12e42e5868f09420b8c834905d249e0bfc92e8977013a332467785c1073105ae05b8687004e07944358157246e04cc8ee81d105c602740078ce91946332463381b905e502de34380270132003c0b59263016d05ae007816b17de02da0b5c00f1b5a06e468f8117016e36b40ee8487019e0efc6ca847909ea1a4c1f889fc823713d4379802481eb045c08d8c5880b313d401240558b821bcc4de40278132003c07a912f00aa40146bc84bb02d646fc05581dd090e009c889868301ee3fc455c839d254611e45858433033e4a540344027804e1c3202ac0f500aa05ac0d6800f00b20424055c4bb0156444a02cc1dd0eb21b64277869d027613742f58059090e49cc14791bf02a244bc25c8a0d222618cc2e88ab920763ed40c5900b1fea2a8c94a86f308f210cc585418b8946193c4988ac882d703d427d413988fe0dfa086c09d1985024623f810c80ab03d48978bed0132003c6bf81e7012204e46bd8ac51aea01541e1413997da2d8c3ac81dd0db2139c24380f70d0642a46c08fb526061d1c3868ed11ae902463ac81dd0db213742f5800f1afe12ec6be84a30b7a44bc04884ef09a6128431986831b0209b442788230c9503d604c80f50272003c0bd86871b4d04e607a8099001e04e40bd86871b6104e607a809902710436271816b022e043209cc13902f7055c435802c8273003c34383db0eb2121c6ca847903ee36b425c868f207636d439486f31616252491090f481eb0e7c04c868701e90436522916d159100e63978729007101e6040886b02ae0104046905b055606ac0d38079249e497207ac00f01ea027467140f5801e16f407a886b02ae010482d82ab013a328c633817b199103d600780b7813a30ca032c6c300ca0f0a02ac1dd09ce121c3ac803b09761b0c02a8a77016e250c404824100e5031e26480ab8d06177a04ac117035e316a03cc69d0ab50096231882d108614d2007c079001e02b404d8094801f031c086835b018e04e42aa80250cc6042403c80f5004a32440c5802500f203d40078c85058e04e42aa8663015606420c5c02500f203d464884a3001e32141638b3b018e04e42aa84b519020a540c58191888632220c5c04116ca12dc24080430bd611b48ea85ff10e220e41174139818e04e41ad810c8273031c00781ad021b01e407a8025190503468df803d010212dc242805501a1031e04a809b00f204e205cc065047102560128079001e3cba048c55502de02e203cc0c700f202441ad807901ea003c04a80a1021902560508094822701045b283eb24c217dc08940958b7a1554012813300f2010407a800f0cc62fb462d8095022e32e421484790c0a26a426389ba821307743ac86d90212044e35a84ee8123031c0508079001e00943318bed012201c4084c1dd0eb21b6424391bf24e60104040863f0d3a104409d84ef056208d411d84d50bb606ac03a84b9125a0cec52a838921d102460078bed00f203d401284b50cc633045a18b4718b618d404a8cb908f2161c3028443105220bc41682c9059621244428843021a07dc3348109060a16f40b584e3012104360388cbc812b06441f5409189f21bcc37b826d066e044a03cc0a1013201e4007809101ea2fb48978b63184a1d6432b80c8812303d40078663013202440508019001e35d46888d7b022e11e41a44091819e192203cc0a101ea003c3318bed013200646128d7d0aaa1d640ee803b090e0f6c31a84a30d3a04ec21485eb1aea024403c826308f21bcc04a85d11f69031e05080c681ab011425b848124c208e493f8a7708b2139c086806112c64652063c0c7007a003c331818b237e1d640ee848700b249e4273907501aa495403a80d301de122c7d441ad835a49ca0e0c08501bd06b63ac81dd090e41d403a823b084d062e00780f5194d05e6939875903ba121c11d907500e9031e0c58179001e44bc5f680f50cc602645b18c2512b60f6c6bd80c71ae9069e25c905482f305e40c5c099003105e600780f50cc602646be8c250c6a128c24380330123003c07a8c25096a198c6bd80cf012235d207ac09f01e904be020808116ca12dc2409261047249fc273810d12c6140a07ac025001e027479740e38946475206ec55501bd00ce25c82ea801f00cc04c800e80cb120427f81468093410c1214043890249841f28458801f00cc04b8025190601242aa8033010a003c02180f5008e0184012866304fa459c3ac81dd090e41342fa927900ea037407192a704920a9c4e2808518c22d9c0974049804a320c021802517de3cda021c6630066021400780430aaa009464180ab008e10a4042827d03ba121c82686fd00ea006c953892d04ee0f2c0d889c480871a340128c83006602140078047004a198c13e91670eb2121c03a904d0dfa17ac903801b009224b413b80b1051e1a3c12392630086069c73f4043804a019479d40338d1a010c0198179013a)) (q (ReplayFast.packedGroup 6 0x48b407b85ad06ba48c40c080170086041a060c17509c60ab41e740878e5e0a8c0fc89210f7a1244426827e80df021c0378687012e032a043c06f010e36ac3438a98810f01bc3438027018203ac043812d09ea1d6424381dd0d0640ec1df809b0ffe3ed2075c027016a04b2060cc310eb2121c0ee80b50d0640ec1df8d93104a36ca037c0c100de1a1c075809b004e3fcc23c8f0b0976121c8208683022240047da86f30e52079a075c06f013603aa088c03b090e410403492d904d204ac38380750036014c14284a106de46942a940eb818201bc3438097004e018425986831f6a16dc075924b19722d2427a86f308f248bc02c8229105220bc416811118de21244298859030232f439481e3030a1e0c0a881b3041d060625d85d9034103ae01386831f6a12ec24381dd20824a8c26e83bf01d603b60f6884b107604347d440eb873a1dbc7f840c180de026c06040e58902011c8a092610bd613744b640c180de025c3438027194e02d63ed81d080df030434380b51af607dc6c8847900de155425d8759090e1a0c9518daf1a621ca40f381cf161502d634380c103ee07fc34180e51fda19e42d884b3004e30947da8d7501da1bcc49a82291a2201644148d29008a04444248181016a0b4c07541ff83ee03042d886870eb2121c0ee8683254617ac26e83bf03fe086439481ed12da213c42986f305d908663418d7083ff3ed46ba8f870ffd07de060855509761a1c01384810d060744611809f0aaa3ed46c0847f0de6079c14381f714761b2c51c41e7829645041b18b0b0bf6295a0f2c29508d1074603081d0818312ec34380270182368c6bd904100dd0306343802703ca079c0ff80c10cf212ec34380270bb21a0c04f802700c22d8c7da8d75034216dc1148d2883ff009c0f281e703fe0302101c88f207649920ffd2ff004d07de13989ee83cf12ec0138c2d16662cc42ec81a1183a079c33c8c29045216dc3418c3483cf17646128b3116661a0c61a85b70de6079c61082870be209bc526903b1491079e24086830976011c8a0814b0bea49844af813683cb12ec24381dd0d064a8c7f58da916e61bcc0e88d8f077e1dba0e8c03b23f6010c36141ab88f20d5a076c9c909c604640d580ed1b2d073e2cb90f4835709340f641a1810648440cfc1ab0c8204da03bc5b700ed063625d8fea8197027c6be40b78e52419a04ac1950641009e0078095004e3cf204ac095004e1a1c04f8f2e812b009c04a8c82815701845b2848111e61b640208081097613bc02184d3033e11b204ac6810d0e121c04a80cb0156109c20240ab8976032c04a80ab0d06444c2d79273051e07748df81510b021d6426e85eb004e0ac405b818d04da213c411848d1e7506360d080391ee5032e01380cb0136009c69d40cb8d0e3cba05bc095004e3cda04ac027001e025405b818d0a8212e42e58b450dc6324c740804b0baa032c43591dd246e3cac7608f5308fe169a0c6c09520e2009c05b800f1ede073c6498e81012a47740c691691d8211fc7ad815108e5073e05b8027001e3a0404a91f1237e19fc76081511eb606be05784790a49032e04f8f4a816f025404080cb0c7602da081c67302d6168c06d84d109b5032e04a9071004e040c02e8133012a1a1c8ee80cb08fe06bc0138ec1012a45a40138151039e149404f80af1ce5073e04f8f42819712ec2408a7700c2032a081c09520e20254013819116762cf4647813318aa477476080af0196322431e8102819712ec020808109022d9493086832076139409b85890a3217940654103a2d6149204ac00f004e02546a58103012e324a081d263001e009c04a8d4b1ede040c04d8f4a8207003c013809503ba040c26e8f5b08f224d44168843021a1a3c7ba410d88f20aba04ac10d012a025c0138c828373044426e8521075506be04f8f48821b009c04a8c1f0d0e11aa04ac027012a06bc25d875903ba1a1c36c868309ca223c08685410b96073c3408061252e3cfc0dc875d21520af433d86b283734414825410d83a2121c34181dd111e1a1c5f784bb004e04341df81b903ca39f45eb8bd51ee211e40aa86f313c6252449241e586ca1c6a0dcc2f11e850436341868717de009c76086c309e20bc408641af812a009c04185470976077434381af0b96258403090be835f06ac3208083037204dc04d8bc6812b009c5ad8b5909761d6424381dd17de1b6434184e5111e353483786f3035606bc2e5921512be25242948479012a35020d7c02709762d645ad81d11a8e0d942db88f90b12281a0d5c0830a8e1282086c0271ce63ed41228f48804f003c01381ab03ca04340d741e5804e0d6c0d741d3803600840e989c683ab25e44bf851712f5074e46e851711c5054e46d815311e104368cd80a1021906e61a3834303aa43220d7c099004e06ac007868d014235fa0d6c09b200906ae34080278142009a0d0c0390625067e3389228818f12ec06340b7810212ec2a085cb12c202da0c8c4bb168a02aa05bc061217e427c92e86d30102485432080f70a82062c3418748812b025405b416b8b96150484d9298812b172c341927b012a19dc90a9177253208b489388c72256149c46640b7a4f6121404a921522ee19dc461822d25310256338927a804f003c01380b702d60254086800f237e47c40a881a11de219fc7fb9263024e402204ac027016e) (ReplayFast.packedGroup 6 0x171a03bc00b01423fe2025c00b007f026c7fe40278136003e00580991e89002e02580970096030c07b808d0016030c03b8045009600fc013800f090e0774968812b0e0e137403a917d0036377c04a809b20123e4480281691f4d0236061807700962fbc07b400b8186002c025803f001e273404d8cc280ef030c02580f700ee11e4013803f0ade041c0254077804e4b4401f804b001e04b4007803f0096002c4e680270ade4b44243868903ba0efc9518077011a02dc2528543019502de7fb8eab1f3a125c80c4077890e009c005868925464b4401f804b001e176404d900900ee3ed2046d029202e0da4815404b807e009c007808d0096064c05b40c38d1a002a025c08d0096002c01f8027001e03848cd8041011e3e4c98d847f013e3a8c7c88fa7070e3bc205bc00b0d1a0362046c00f007e32d40078027007e002c2b7848703ba4b4434483bf111e05fc6ca8dad09ea1ffc6da400b807e003c7f1800b007e009c00781931d2e030c025800b01e2009c1c08477008202340a88fe9263603ec01f800f0232040404f8131016e1a3c7788fa70b4e3e4205bc4e30946046409c853d14261f4c42580b705be159209cced302723c72098c00b0186027c435803f001e3eca080c119009600fc0078f0f2022169c7d0886b013e4012061c02701e24b4406140f1804e002c020931b0326003c01f80f112de040475d8eab1cde0d6475a410180160104013808d02a24c6c01f80f112de040401f800f1fbe128c01f800f03563f22080c03f001e40a480b81af1e1d03c6020801c8017038404b800b018700fc0078cb48177011424084b725f608e493f8264803b0ddc1d8400b807e003c0618aa1018602ec0078027007e4b443ac848703ba13742b783bf001603c408086d90aba032c16a809b003904062f58dad1a3e362c6bf8da702560a644b680751b6a421c2ee85188177009c007803f0016030c07880bb020104a614d896c817703c4061800b004e00fc96884870aba02ec065c03f001e032a080c48725a2347c095917d06461572078c0c3007e003c55081dd0016030c26e8027090e4b4401f856f001e01f407081290bba13242548131089603c47ef8175094e0402094c03f0d21040686891e105363d42070c03f001e35ba061c00f004e00fc00580c300c2121c347856f25a207741df875902020384034812b0e0e4b6495184170b2e006c28c834d0282453452140e1890e1a3c3a580610ade4b440ee83bf0eb21b640ae86fd0bea06d4208813b1d7e006c45180e08203003c013803f0016030c03084870d1e07743ac8437020201a4095819525da109420b859700ea102c55c82fd07cd04060ae8e9681870184243868f0ade4b440ee83bf0eb21b6401d80bd08221a7409d80690e7a1d1c3b086fd036a006c2ed842f0d1e13142418fe68017009c01f856f25a2121c0078bef0016347c7558ebb0186032e04d8ea28187176434792a3021a3afa005c027007e15bc9688487001e002c6d8901d205a217c2ec868f25460434819400b804e2fbc01f856f25a207741df800f01860404065838305860604007803f17de009c2b784a70eb217ac0ee84dd001611e409441819b2a36b46ae8d8b06e614ba065c027007e15bc96881dd077e1d6436c8487001e3d0438080cb025211e4098c03f020f003c0834129804e4b4401f856f01363e9c0c0913b00cd032e93c8d951b5a362c6bf84f508f20a645798a7b15e2187c0654101804e410401f84230d21030e01385d9007e15bc96881dd077e121c3ac800f0d1e4a8c28c8129020206b425381310506165c2b981870aea030c3b084832062221c78e4131894e121c013803f0ade4b440ee83bf0bb21a3c951851905ea04c4820849517de00ec007827d0dfa26dc826805304920a3c0dc8ee1110e3f7a0dcc187075d06b66ca8dad1b6a043623c80768203121c2b792d103ba0efc2ec868f254614640309041092a13743ac85eb086e067410984470e46068420b81012412102c1f0828f091a21d443d883b0f8206b46ca8dad021a36d20d6c4a704ad06868208495033a111c39d848700c2077427287590dfa42a41948053069a415a0c0c03f001e3fdc49a9008825b026c804410781363fda07bc03f001e026c04b8cc281e300fc00781ac807f1a0401f40438756010c4a9852b1189010e0dc851f119900fe0138043007e12ec07286871966027c7d840e59fd2064c034906922d21d64243911304760ee2062c88f2076497201fc043004e00fc057c68711e900fe02180270d06064c435803f20ee3b6494a931b12de0a3c0a8814b01ee041c062812d01ca4b44015809f18b100ae29e872f0946138c057856501e2212c45987d30056060465b40e58a7a068474a8e9901ca16dc0de8a271d1d068629e872f0946138c0578565109e211c429904511063f840c0c4190b764a42096c72f004e064c7318ee309c610642dd86f301e23b22062c4a31f821ca42dd8ed70a7a158c062884b090e1f4c6548a131d19041e01381931f6a10cc2dd8ed50a7a3a2c0e180c5090e329a07bc74b004e3eb47dd80f725a2027c65740f7804e3f6c39584191fae16dc3798b2504162baa075c4e307be284a065c23b146101be08c8138808701bc0218097004e1a1c1f640438086027c3438d60808701bc01392d11845005e2e984c1010610ac0e392c30a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x387207cc007188d03de0038e0881c3001c5c940df800e392a068c0071749030e0038b9e816f001c5c440a1800e2eca04ec007172d026e0038b86812f001c5ce4095800e2cd2039c03b08b61b342f3807281171d2c2228a2c805f019c3db88270f7e2214411802f02e60a8c253847900f618d497584ad0c0a411c84591d52372118449086690e12133c2f685ef07fa459203ec07b0946022425584f5094616c429d87b70f7a20dc296884d030a163c31b863922f2078c2b183ff03d21d5203bc0272346198c06780071c4a38a4331808b1c45016e23c860507c5013e0038e26805b2b9c3be8b2c804f001c70c40198c2a1f2c7c2400b805a1282003c04f0032016c01380070016037c7e9404f809e006402d8027000e002c0569022809f025c013800b009e02740bd8cd4809f009c03b4019803202840b48095004e001c06f807d2476013a03ec0c30142002c013800701be01f404ac0a1004e001c06f8095014205a400c800b0186336c7b2819b01350256050816900321a048a88f3d012a028605b81690032009c003800b19aa48ec3408ff92046028405640b7813a009c00580b72046030e3408168816f009c00380ac8033001c0058d9d004e001c00580190d02367a04ac027000e037a049c0f9159100fe31a83cc805b07cc06185a2804f009c01f802d00b60e7c340802d804e00fc016800b00fb027466d403f812e15540bd803e809f028400581291ffd00b62aa8097005a04f401381d9011e00fe005802701423eaa016c00b007e3eac016919b012d00b601f8027001602540168ffd074a025c2aa817a805b013c04b8555001600b47c5817b0016013c1c68026805b02dc31a84a3004e025c005807d031e3ee414f80d1005a16d4049809d03c20b62016c09702ae013c0138555001600b404e8cd681a3009c04b866303b2155403c4095807e009c0ec80970aaa002c774808f82ae2472027c09710d6009c005808f009e016c0508ffc809f155404b802703b20254047886b009d032e356854b018608142d140c38a964c7204fc6b10c8a283204ac09710d6009c0ec81790129013e0848094807f0284013c0970aaa002c01f864700b6027c0278027018614ec7b080791e8a0b1c45a84770065030e005803f013e013c03e84af0c8e009c302844b0946016c04b85550a3a204c64582c701860422027c0970262013c23b83810c6a128c005807d008241a422c931b051e17ac8ea8871211614b4088404f812e013c251800b135e20a443980cb0e5e3e4c7dc40cb8c6a48e204fc03f00b6025c2aa800b013e2f3c7aa83eb02ae034404a409f812e016c2aa800b032616547e1409b813e3ffa01fc09b007e05a204dc09b02d2181422f800b1e6a025c8cd80410cc61554005819301f610a483482d51f560b1c04f86890cba197c3ac8ab7198e1cb466e409b8cc6025c2aa800b0136032c0c981131f85032e5e88bcf1eaa04bc1f540c38326055c7a2409b8cc6025c2aa800b202a30347b1819307d5026642388710c5a11540f64097800e0382025c18324660b82003c0070131003e2628308800f002c00780070d0e3f4a003c007096a003c00580c302ba07742438bef25a21374347804b02823b6c7e68fcf1faa058c29e81bd094a16cc2af91eb01ed012e030834d0d1a105a003c00700163a42013c00b1ec6016c7b2400f804e003c005809b0195003e003800b0b02026c74e84870eb207745f785eb1ff2003c29d80b50e0e3fbc1df80b300a6025c0258ffc812f002c0948fff094a001c74e8bff00c201f484588710c5a025c7da8fb90bba10f421241298016016c3408ffc81ef14ec2c94099801603da003c0990016001c79a4097894a18d41519052800f025c00341118a7a3c1a05ec635152d001e003804b8d1a04b201fc68100163f4a003c03f00b6001c0058139025100fe003800b204e1a1c025400782d202f408884a70cc6002c03e8007090e00fc2b7809b01963fe47f7853b0435001e2438006817b11dc088812d027205a4003c635096a018405e800b0eb24b440ee803b0bd61b640c0806909de104426a873d000e061e96e8fb8800f129c00583290e820b147e780071db506060ee87590db217ac030800b0bb24b747dc81a1082e10bc19d80bd065a06040ce920904260554205841310f106067dc891f25b505a60058fd08273002c0988687204d04c6005805b1fa504b6005809b1f55032e9688ffa807f002c8d180cb1fd612ec096800b007e1f6c25386350262026c0058fef1dd2112c5ba4131894e176400588d10e461d642f5864b10f61f040338a751f7104b6005812981363ffa088c00b1959012601882a10be20124044410783f2416418740d9823211ec1889090815f1294907405b815e1a1c02d81070d0e0364057800b0eb2077496886830bd613747e68fab1f9e04a47ea410781b21a1c080805b015d040625d904081ef025c65640d9815e1a1c01340cb81363fea057c64701b2032c05780e081e312ec968811081970364323800b01963cd407b868701e2143207bc00b1e6a002c25d8b45013a32b2078c4270c7d0366323800b01b212ec07080e510d602dc04f8cac81c3002c6b340d98016032c06c80a11e69036643580b780163eaa04ac00b016e0252065c00b1a8602843438d768187002c04c8f34816f002c05083d2812b14347a2408d87f2) (ReplayFast.packedGroup 6 0xa5c12e857f054605840b484190a820a9415a890d218e0cb449142b5802a006c0fb81fd040e4a643c7806d055302940a042a5888e197c46942658b9e0992148d13f09a247a2132c4b90a82128403089610cb2099212ec4b904ba0e84205929884cb481426d425f886a203494c425b814a0b8212bc50502d60d2c3b1423781b613f20e1c5bb038505de7da82210ea607420b8c0331f7e0ba40b8817705be064c16541c188020ef41d041b9814608fa02dc4b70336037c25c81ad09ea198c02d41998332002417541a3814e08fa0ccc03305d9063e22584ab23c105fe2ec9118807b21b401e81570576416a077c68f0d0e1a340bf823f01de082a0bfc0e10b5e05fc4aa827e82ff03842d7868d01be16cc252845f0896082c0f38113095a18d40a782f305724b4441483a301f1038607085b102790596052822082bf089c07c4159814a0bb2077c0090225038e252807b005214744b581fe81c312e40de40d5833a17643488a7503de412421c85450ed20674832821722624a9c47b408f8272422c094407f894e1a1c97f808f00fe21c432785eb0eb20c7a03fc4a700fe21ec3e082570896035414c818110ca1e7c0dc40d5a082498c5f784a90592299c163408f894e0abc094828100922fbc0aa828481030abc203812880ff01fc14f82eb10ca498c114407f833a422c29c88fb088d00ce3408219233600ca01ac081047d00ce834803303b2021405682b504ca00d4019819300fe0e04240808e80ff1a2403f408f828207a40f68585027901fe01a817f090205a40a081bd03da0dac09e4035856a099415b82b50cc60f141448033006a15540c98487054a07b409e81e90c0a11e418b8429157d00ce0cc803280f315540e04033856a00cc097833d04dd00ce15a8663010200cc12582db050e01e406a81ab081a0b5203cc2db04e2092c15a82b7057a0c640ac81150266262a038c0a9028100ce0a080a903e5002601980090152038c0a0400983ee055c0f4803303b201c42aa808f051200cc33180e300e201fc0a0811503b21554323800900f206f2004d267108e212c00487d310ad01fe019807101c601fc0709295067903862aa81d9011e4a54137408f82ae063c48e407f8066076403885550c6a191c331807f011e096c1379069051e01e40d180f6811f21ac0fb407f81c6050405480338066010498d81f2806701c401982a30aaa023c03f8f930511023e047824a80ff01c439784a30c6a41a4147865100e2059439780410a7a01fc251887110ee422c426856509ba49840f6403380e21554071866300660a64760829103263e4c155922510e2209c1d183eb052900ce07780e100e214f4251807f01c6094428e81a1013600cc2aa866307d50386071814100e2057c019853d00fe128c2aa86630a3a3e4c070823709ba138c020926104fd038607083eb03fd03be01980710a7a01fc251855501c6198c0c0851d0b2a0a12019c19300e2128c03f80e304a214f428e81a105ba191c33180810176120401940e3810a49cc07182a901de02b40ab92730552191c2aa806881c7121c33186470066121c83685eb24e60a3c03880e310ee213425188f309ba46fc0a8813d22f206f2038c08500e202b2077c071090e41b42f588f309ba46fc0a89273051e198c1e286470aaa128c0bd80e310ee21348c88343249a4954273807501de097c843834903c2122c0f34349890e00ca1a1c5550c8e18fa19fc1d10d1e06b2038c071004d0cf60548258866f12ec26443358662295c4a484c712bd0cc659284c716150cbe4e79141098e257c59286d514ad0cb644786cb09b500362bc83d70aed0026251800d0012423a195c29b03ed001e0038610864b001c8854321800e43da18fc007081d0c660038396862b001c1ba4313800e0dc2188c00706f90c3e00391cc861b001c6e3430b800e1f8a181c00717550bee0038ba685ef001c5d642f5800e2e8a179c0071bb90bbe0038de685db001c62642eb800e313a174c0071c9d0b8e0038e3c85c3001c71542df800e37e216dc00718810b560038e2485a7001c5c842d1800e373a165c0071b950b260038dc8858f001c6db42c3800e36e215ec0071b7d0ac60038b80855f001c71f42ad800e38ca155c0071bb10a8e0038dd4853f001c6f2429d800e375a14cc00718710a560038dda8523001c5c1428d800e374a145c00717090a260038e12850b001c6e14283800e2e62140c007188909fe0038e3684f7001c71c4277800e2e6a137c0071c0109b60038c4284cf001c59c4265800e37fa12dc0071c0509660038c3c84ab001c7034253800e36ea128c007187509360038dfc8497001c6f64249800e37ca123c0071bc509160038e428483001c729423f800e33e2117c0071b9908b60038dc48453001c72b4221800e38b210dc0071cbd08660038e1e841f001c6fd420b800e3922102c0071ca107fe0038e2e83f3001c6f741f7800e38420f9c0071bd507b60038e1483d3001c6de41e7800e39120f0c0071c7507460038e28839f001c6fb41bd800e386a0dcc007189506d60038e4c835f001c72a41ad800e39620d5c0071c4506860038df08337001c7204183800e396a0c0c007186d05a60038e208283001c61f413d800e385a09cc0071c1904c60038e0a825f001c6f4412d800e383a094c0071c09044e0038e468223001c72e40fb800e)) (q (ReplayFast.packedGroup 6 0x743a98081090208e41c58098803b007c03d86350a76129410080810902160423f801d077622dc34780bb025a0b440ba8048803b0074150868f0259007643885810c8e434412185f1003a01141294081894a01ec09482a10be209c404080038006423c438401f8a76160431a84a500f60ddc0578201003e02e6347819a803f01ec29d84a5003e02be28e827e803f1d4c2d987290de61e04459884910e6007c0f1409f83fe0a140b6819a811f023c0a0806d011a08fa04ac0a30491023e34680fa811b02940fb4089814a092a043c481096e08f4264406d8432002401980fa80cf41c411f405f81460502017c02f1f4d012e04181a6808700cc11f802b014e0b6c1ed81aa805709441ed81a0802f092405382d48017028c0d04005800a002c9688017047e00cc0c9804b1f2645a40a8804305b60bb407c818103320a64015826c8087005c11f916902a23e4c025819300660014005805f05c20af414e8fa705aa128c397804280bf005c11f83810902012c0c98033001609cc033800900bd019e165824705c6044c50990df078d017e00b823f22d205447c9804b032600cc968800b01f6086409e8289054607a4015c6830055005e9688141014a4b4400b8141000a174c005805f0356274c24082d504de0a1c344847f04e2143a02fc005002e017c11092d10282174c25c800b08be0e8c23e8829105e21243e887a30d123ed416a814f0b761bcc14e80af22a6284c26e85eb21560af202fc681002f017c96880050016005c033816314be0a72033c05f002e019c2e992d1000a002c03682db053a1a0c01482d5094a3ed439485bb0de6010c08382bd1f4e4c0c047406d80be005c03392d10972002c2aa829b014a297c34180f901ae1ca44d085bb0de6213c0608823030207948bf930304b217ac1974067a5a200140ac82e080bf001402f825b00be00140b2805f014a002c002806708560af40ba85d30a9a12e40e385a90ea2020c0d3871712c24b0c2528049007e09bc05c81aa80cf0c74052800b094a01ec002829d035614f428e405fa5a20502002c5d30972002c346805f0d1e1a1c264847725a2120417682eb03320a040a784a3047e12b4002829880bf017c346800b00ce08fc34781930d0e012c151855500da00240b8811102263efc165872d038501b62aa818304160ab411784a306160c34021406780be1a342e984b9001600a43478687099212040a7831500ce01b40c1820b055a086c2dd808680db14f4071811102260b8c7df8353234e0e8a033c247053e25ac155405f828608fc014800b094a174c21b84310d1a12e43478687099211dc240805f0222091c089818305c61bcc1d186050a7a058c2dd8829105e1ee442487a30112157c8a9822309ba17ac4e7813080bf12e42e984c909021a1c3478143047e002c252807b086e10c403382a7008e052c942806d0a7a058c02f8729012a02340f64095841616ec02186f3045e023e0ca89e8811b14f4252807b0a3901b617982ef053e0a542dd86f301f9019e033829f052a119414640678052129403d853d02c6017c394806718a62684077406780f6211c428808f0f821cca02fc21b0a3a066a021c53d01d5002e005804300be08fc0f580330d1e2ff202fc00b00861a3c04a81eb1f4e017c49384a725a21e7c16d82bd02e6019c3df87b71046209c0368221009247541d1826f0bd602340d5405f812a002c347805f05c10256021926311aa029402f8043001607ac28392d10f3e0bb41368181012a1a0c175409580ce1efc3fd812304b2208c2538267012a00bc8ea82810bd60236240914080db1a0c005405f8d12002a021c00b00be08fc3478043009d017e01982e90d0600241024043a5a2300a005c027001600867f4823e8017173c2a0816104ca002c0108687065a010c02f8325033a10dc0b483f52095010e2e791a30d0e12e40058161010a150417e804300da10ec04688e525fe2382046c023002a06740fd82d705824a64090824e80db008c00a85a509b6067416b844d21ad010e17f85cf0d0e0cb40058217042a010c4918168808715d408f80432096037a02fc5cf0d0e0cb402f8917117e244c295808d01bd017e2e789130d0e468c4d9805f111e245c036808d8efe1dcc85d890d03b6246a036c0df0a26120483d891080bf12e42e785410aee107c06d843b25fe496a010c00b04ca058404285cf065600840ce825f057e244c485805f121a0e6c48c8575121e01b40fd82d7253224248668393120e0b9c7d3406d921a244c0ec8581042a22fc29085c310c220f426689110b42023448d405f833a005400d81fd040e043c94c88bf03e21e3c483806d11fe017c17282da8043099419584b90016020c00a802102c215042e78961010a07642c0844711ca1b54447809f07aa244c469891702aa032c1898749021e1c3c94c82cf0392072c85c80e8819709d448588d300420e441e8890906be1b0418d817d101604fc3c388e90b8603fc887409f8016239444780830b9e027c0aa88df11b2238c3bf8168813f1e7c0f4408d8eee0232005c381001612e42e78541013e19cc2d1409f8b9e002c24084b90a8212843208161013e08dc339816a813f173c0ce841f04ba0d1c83d400b82c2173c1c084810972150400580cb013e095a132c16101f509762a084b912c20a420b0c265146e0a242e7868d03ee) (ReplayFast.packedGroup 6 0x13d408c804d0de616dc012400b805a004c00685d90bae00fc0ee8141009e004c0208047047e0254005804d01460156161812f049a01bc16f404f8026003401f84c708ad00fe0078029007e176425d84e509d20efc2268569005e12843218641061e11e4030858901a20ac405b84f5022e268a01fc5d9097604cc0ee83410b120d1c19c8134805f12ec04b80c30b1100360098029001e12ec343868320761324243844d08a20504006882b02660f644b7823f044e28fc13981d10356182c7da400d801e12ec2648451089a121c014868320761a1c0168013007e26c4280830723ae0d8411b86b1038a003410a818b046a08fc05f832b03be00bc16f403f82820b54052823f1fd202a4124402d8d02003a00ec48700a9004e00786810026007401a4013802612048a085f5008e498400784bb14ee018409b401d8026011c93084e5090245042fa8029001e1a0c10184bb14ee006c23784712132250c8ca82630696042c00e85d90ae2054c19986870282084403188bc803b020c272800f0d0600a43438677003a15d43a190c7125e0c4c469401d893e127404184bb0af61c840e090831182412c0ce824c80271204014800f0976004c479801c8027004c238802d0c12005411940138026015c22c919522e61824236402d94ee11bc23890990c1204da00ec23f001e0f0c0a08481031a007401f8088803b1a1c007c21901ba00a400780cf0021003e007821900f201da007c04f050a00740d0827f022e00a40f085b903ba0efc27484870eb2086403c9279047e059c016800f0ae2016c9539081134a26ec310898e80b7007402781a1090e08640ee802909d209fc0f085b9050a045c03c823f02ce0efc3ac9279005a003c2b8856d09e613dc1418277013a139428c920707e2016c28b86f315ee27fc0cd86070c02187c0dd868f146605348278705028d016e1f8827f034207842dc8af91642281c31081b70b1a293414a8b2706f6466471a8134801f09fc00789df12fa145c2f389e8801f07842eb888f03361bcc3a988e3001e27ca016c27f005a016c2eb8571111e06fc0cd405b936a2c5c2f3861d1631013e01481dd077e121c3ac8219003a49e402d804f05924c5c116405b839e4c5c124404f843201e411f860503ba13a42438167027a11e48db8117020a26a42b885e715ee144c582402d95de15c44ee401da5fe07b401682190c0a117c00e81d900521554056804f05920af411684f5014a11e41f18140809f15540ec80ad0c0a117c2ec804f014a05040ee8759077e49e402d8479236e2bdc28a851313524a9c582405b8bb229cc3ac85eb0aaa0764056805b0d12273432d817f0cba4a8c06f8311151e2a2c3bc8a9080b715540ec80ad0226035431a8186809f013c008402d843207642aa8487002202b200ec5d900520204243803b0d1e056c00e802d0452086c086820a805b007497f80810eb249e401481dd077e121c346802d035e4c5c089402d8d1a020400e807f1fd208fc253803b090e1a3c0ad92ff0eb249e482081dd0bb2181404381510aea01240168207060201d2016c635095217ac01687510cd221fc4398325048500b6347802d04fa0bf448f812d0eea2a4a016c05b00d60ea422086290059021e01d84870d1e056c82087591fd208fc03085d918e21a8c2cb873d04fa1fdc18989c480ff3fa411f84a70c6a121c2ec8a730eb217ac02e807b00c2067422387230c9621c441c92eb058a0ca420b9209064201fa00ec68f0d1a3fa411f92ff0bb200a4171827f03c20abc0cd809f0b6e1bcc3a9801c81033fa403bc011047d0156019823f0d020042027c077044100fe02f823e805302048d184870282028c014402f822601540884029897208fc0148b4500d900a62a084b9006a128432085cb047e00cc4b08061231204dc240913f034a172c2a084b90d06040a00fc033034500460a080a3014a007c0148011028202940368219005e07440d582d50962424441788850d123ed40bb86052516075a017c68d0021007e00180268023050405280a300da000c10c8011003e00a625b806d0432050424092ff25fa08e426481cf0496092409982c30bae166423f811924fa093200fc0a5036a013c122847f090208e4347887d0482080c93b4011828202940368003043200440da82e9009e09ec05e81f480230504052806d0432021c2ec801105c607840d5827f0d1e066c3a985b70de6007404f819709d628d444f401d9282067421b913104261e34593401182820864036808701f6112c0a0802900f6013410c83a310620044417888508fa12b42ec80a500da18d4253803f24021b8429c801d02ee0b5483e81ef005e0af200ec21902820e8c417888525d60b14253807b08fa01349008539007e119431a882d10861e8c41488730c0a176405180a500c201b4347801d017a160c2c580a101be04b483e91e705a2137408c8530803b079c00f833f0de6411c317853f0039021e05280a3039e092c16f81a1017a4c8a036c00503e6050403681b88007000c0a0806d047e028c0de8081800a07ca00fc0f7000a04ba00ecfbd000a07e2001c06d047e050405282190a761604047863500da08fc252814100f6000c16a82010356191c252837704de01240b780870495000e252807b003e007412a82a10be209c40018242803b01ec31a853b094a08042d8801f0962))) (q (q (ReplayFast.packedGroup 6 0x121c3438a2307f617ac0ee84ed09ce13740058061094a05bc009801504d24b6435280170d1e012c00c8093009204b200cc139053e00c41508124802f000428080b304f20cec3808b1b002e04e41148bf700620a8403e4017894a46cc02480f6802b1d640008045090e1a1c51183fb03ba13b413e80750bd2179c4e2401382de0abc04980b8801b017c0f9400980120004006801305be00140d780170282121c0ee8759025647ec03a82e3077e13d400a801904763a7a00cc013002e0504243800100120b7c095807504d600348fd82e30eb217ac00281af01e208340c1401784b6004e009808d0281004e00680090026005c178824a802f077426e8759090e0004002812b23f601d400b80ed03a1005e13585eb053645fc4b6887503c2210423c916280271d642f5800103ba13b4243800d0012129403d855500263ed4126829b000a04ac8fd8707035a01d48be819b077e006c29d844b095613d4130821b097603c452b832304761544544401383ba121c0068001008a0024009824b0002011424381dd05e2004e0008005025647ec2ee807522fa0efc0698518801b0024252807b0002092408982d5000a0a6c0f3853b02be47ec0ee875904fe13742f5844b095625b413080df0d06082a004c0a703ed001e03380018002001c013400180120014000814100da1a1c0068013001200040368687000a092c3408683001e09340a08007014a08fc12480c520d245a437985bb08fe08ac19840138012000403686810d0e1a0c0a0801305c23ed404882d4802701c4000c009000a07cc03080010d1a00243ac8657003e0b4c89780c88003000400485d10972444a007c2df0e520932000c0610012001c24381dd0eb2000400782b105a21ca4116813b111e1bcc03290f5161611e4142400f827a00043ac81dd090e01840048005000e104409d888f00ca43d400b85bd00120014243800103ba223c003841100c204ec032875921ea005c0348013001d005e12681a10e523b42009c2312099003e08b84870012039c25c800503ba00ec007888f00c2001c34e87590276098c2648013094218cc36c84ef09aa43d403484110002128c2f5858117a601440298017003208fc939810902f64a54147823b253e19d401c82cd05b22a9408e808a80330184002808510f206c40d4828f253a0d540e682b2802f002400291bf047e21e414780b1125a0752009c02305f2074a000c1dd0eb21b642f584dd0076121c03080090972001400382cb05be0bdc17d83030222003c2df813b022601a444784ef00ca045c379821f09960b8c23c8305066a0fec41f88450e4a1c9c3968b050fa21e8c3018001239218c2004c007004e002434081e9002604f400b8481037a050406c81ec802f04f40098141037a1a1c00c823f11e6001c09e8013028206f43438019047e41b434e8017023212ec010906922d2132406391730476082423f8273131900863438007015606aa00cc0a521a20cac170401781b206f2009c13d03d206f43408687002608fc8688015865603ea009c4bb01ca0642004c1bd0006033c09e81dd077e00ec24380070432002414284f5085246da004c219001204f400181dd000e1d6436c84ef09aa134c06783bf0d3a00ec2438013006a08fc1938033262e0b8a009c003001e1d6406781dd077e137401d848700f6129400c81ed22f2211c41b84b10b6214ec27a818f0b1e18cc3328b1712b2290a004c0090431003e0a88175237e08fa004c4a3027a16c429d800303ba001c3ac86d909de135426980cf001208fc03d800f02a205d40b18285058e05140a4885503660612007c009047e01ec31a84a30006077409e84dd019e063c0f6400d857a02a4161400b8b5e038426440078052003c0098007010600d40058141020200341648285045a0b1c3fe82c2801b003c0058141090e004c01481dd077e001c00d875900e61a1c08080350106008c00a84bb02aa005c56781d28017001c041802900ba002c116800d0266424c1248189022a22ea006c0130bb20082005c007006a003c00586870449002e007805d000e00d400a8119001604cc0518683049a056c37988cc8017001c01a80130052003c2ec86870019001e009800f0976002c3ac8141004a176400382770506011c0d04007804a17640058759028200b4007847d000e00bc04a8040800f1d640a0804d0bae17642d7800f097600a401f8007016e026c0668054800f1d640a085d70b5e12ec00382f501a2011e2c480a30083497411f40078eb2050408c804d097612ac27a80a30b22016411f86f3000e018492e80a1033d00fe0a0804d05920b0c16884ab01ea046a012c00b0eb205040098021004a08fc01f80a3058500fe007800b0eb2004c0168141004200a4099804103c20a0c13f82e3034200fc08c85b9139e26e42f881288083003c0058759002600b40a08021004a0cdc11f80290266013404a8041139e028c3418054808305042278345077e12ec341815b0d0e089c08c8041124a067c0aa897f12fa144c4bd4041814602da012c75902820084014800f0976010492e8345077e009401f916923de0544492828b018602dc09380d0807f137425d827703c206840cf87cf05290096014813305920a1411682c309ea16e407a89b480430084007868700520894006c4bb014a1a0c26481d105aa06ac7da84770956) (ReplayFast.packedGroup 3 0x131410e865d061228aa003c68d00070004003800317de0044004868703ed0026003800100062fbc1544007800e000e0138001000608fc0048179007900260008003047e064c0f98071000608fc000815703ed000e09e8003001600048fd812b001200dc0028555090e07740ae87070d1e0efc13492d900364c0c35283ee8007002434380028017002c16f805f001600040228009090e1d64343818314460fec17184790c0a1a3c088903b10b9002e000804500121554006805d090e07743ac8687001613b451183fb0026083c015860508f2251c57b868f098a0934007903b14ae1bcc1984013801a1d640048001008a)) (q (ReplayFast.packedGroup 2 0x1e002847900061a243468033047e181426c8b050de63ed4149812c800b000c34082190006191c3318005011e01743468042800b198c0018033047e001405a8010800b001c0028663000600cc11f8647000209fc0d5808f0d12121c0ee875902562734981819b0e0e01d41df81290a32006c02991b50526) (ReplayFast.packedGroup 1 0x3003a0004001868926060114340800508be03cc22c92790cba04f400186890d1a1a040028033047e11e40038221043604e437982931501))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28744 : (runProg 6 (evenMask 217) (s28744,get4 s28744 0) p28744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h52 h71 h85 h98 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7673,(R u1 Z5 1)⟩,⟨Z809,Z5272,Z809,Z809⟩,⟨(R u91 Z1580 91),Z6498,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2595 52),(R Z7083 u71 71),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3822,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1032,Z5470,Z1032,Z1032⟩,⟨(R u104 (R u98 Z1845 98) 104),Z6779,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7200,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4258,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 Z1245 120),Z5776,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2217 u108 108),(R Z6895 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7368,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z698,Z4924,Z698,Z698⟩,⟨(R Z1469 u21 21),(R Z6104 u71 71),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2382,Z6981,Z2382,Z2382⟩,⟨(R Z3285 u56 56),(R (R Z7496 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7820 u108 108),(R u65 Z28 65)⟩,⟨Z894,Z5349,Z894,Z894⟩,⟨Z1628,Z6717,Z1628,Z1628⟩,⟨(R u52 Z2657 52),(R (R (R Z7106 u21 21) u71 71) u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3873,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1114,Z5527,Z1114,Z1114⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6803,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u121 Z2934 121),Z7235,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z588,Z4410,Z588,Z588⟩,⟨Z1345,Z5844,Z1345,Z1345⟩,⟨Z2236,Z6916,Z2236,Z2236⟩,⟨Z3155,Z7399,Z3155,Z3155⟩⟩,⟨⟨Z715,Z5010,Z715,Z715⟩,⟨Z1508,(R Z6146 u71 71),Z1508,Z1508⟩,⟨Z2427,(R Z7021 u108 108),Z2427,Z2427⟩,⟨Z3313,Z7555,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3727,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z925,Z5383,Z925,Z925⟩,⟨Z1653,(R Z6736 u71 71),Z1653,Z1653⟩,⟨(R u101 Z2738 101),(R Z7144 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,⟨(R Z1146 u85 85),Z5616,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1998 101),Z6826,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2950 57),(R (R Z7294 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z640,Z4546,Z640,Z640⟩,⟨(R u91 Z1382 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z6937,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3202,Z7423,Z3202,Z3202⟩⟩,⟨⟨Z747,Z5046,Z747,Z747⟩,⟨Z1531,Z6294,Z1531,Z1531⟩,⟨Z2454,(R Z7042 u71 71),Z2454,Z2454⟩,⟨Z3380,(R (R Z7587 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3760,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u91 Z973 91),Z5426,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1786,(R Z6757 u108 108),Z1786,Z1786⟩,⟨(R Z2804 u102 102),Z7173,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z500,Z4166,Z500,Z500⟩,⟨(R u8 Z1204 8),Z5736,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2129,Z6871,Z2129,Z2129⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7330 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,Z4666,Z679,Z679⟩,⟨(R u27 Z1399 27),Z6054,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2352,(R (R Z6959 u21 21) u85 85),Z2352,Z2352⟩,⟨Z3258,(R Z7469 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z783,Z5152,Z783,Z783⟩,⟨Z1547,Z6348,Z1547,Z1547⟩,⟨(R u121 Z2516 121),(R Z7063 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3437,(R (R Z7626 u21 21) u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7680,(R u1 Z12 1)⟩,⟨Z816,Z5306,Z816,Z816⟩,⟨(R u91 Z1590 91),Z6578,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R Z7090 u71 71),Z2632,Z2632⟩⟩,⟨⟨Z272,Z3833,Z272,Z272⟩,⟨(R Z1039 u116 116),Z5486,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1874 37),Z6784,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7210,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4318,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5782,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2224,Z6901,Z2224,Z2224⟩,⟨(R u57 Z3111 57),(R Z7380 u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z702,Z4935,Z702,Z702⟩,⟨(R Z1495 u85 85),(R Z6112 u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,Z6989,Z2392,Z2392⟩,⟨Z3294,Z7503,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7835,(R u1 Z36 1)⟩,⟨Z906,Z5366,Z906,Z906⟩,⟨Z1632,Z6722,Z1632,Z1632⟩,⟨(R u52 Z2667 52),(R Z7113 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u8 Z370 8),Z3879,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1133,Z5546,Z1133,Z1133⟩,⟨Z1958,(R (R Z6807 u21 21) u85 85),Z1958,Z1958⟩,⟨(R u121 Z2938 121),Z7262,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z596,Z4442,Z596,Z596⟩,⟨Z1355,Z5852,Z1355,Z1355⟩,⟨Z2241,Z6920,Z2241,Z2241⟩,⟨Z3172,Z7408,Z3172,Z3172⟩⟩,⟨⟨Z719,Z5016,Z719,Z719⟩,⟨Z1512,(R Z6158 u71 71),Z1512,Z1512⟩,⟨Z2432,Z7026,Z2432,Z2432⟩,⟨Z3337,(R (R Z7569 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,⟨Z930,Z5397,Z930,Z930⟩,⟨Z1658,(R Z6742 u71 71),Z1658,Z1658⟩,⟨Z2771,(R (R Z7156 u71 71) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z481,Z4098,Z481,Z481⟩,⟨Z1167,Z5661,Z1167,Z1167⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6837,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u57 Z2955 57),Z7301,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z666,Z4578,Z666,Z666⟩,⟨(R u91 Z1387 91),Z5984,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6943,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3206,Z7429,Z3206,Z3206⟩⟩,⟨⟨Z757,Z5083,Z757,Z757⟩,⟨Z1535,Z6306,Z1535,Z1535⟩,⟨(R Z2461 u40 40),(R Z7048 u71 71),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3394,(R (R Z7603 u21 21) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z181,Z3794,Z181,Z181⟩,⟨Z985,Z5432,Z985,Z985⟩,⟨Z1808,Z6763,Z1808,Z1808⟩,⟨(R Z2827 u56 56),Z7179,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z506,Z4194,Z506,Z506⟩,⟨Z1212,Z5745,Z1212,Z1212⟩,⟨(R u98 Z2160 98),Z6876,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7336 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z683,Z4686,Z683,Z683⟩,⟨(R u27 Z1403 27),Z6066,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2356,(R (R Z6965 u21 21) u85 85),Z2356,Z2356⟩,⟨Z3263,Z7476,Z3263,Z3263⟩⟩,⟨⟨Z787,Z5175,Z787,Z787⟩,⟨Z1552,Z6382,Z1552,Z1552⟩,⟨(R Z2537 u97 97),(R Z7068 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3446,(R Z7636 u108 108),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7721,(R u1 Z18 1)⟩,⟨(R Z825 u72 72),Z5328,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z6678,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),(R (R (R Z7095 u21 21) u71 71) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3858,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1106,Z5501,Z1106,Z1106⟩,⟨(R u37 Z1885 37),Z6790,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R (R Z7220 u21 21) u85 85) u108 108),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨Z565,Z4338,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5789,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2228,Z6905,Z2228,Z2228⟩,⟨(R u121 Z3136 121),Z7387,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z706,Z4957,Z706,Z706⟩,⟨Z1500,(R Z6124 u71 71),Z1500,Z1500⟩,⟨Z2404,Z7004,Z2404,Z2404⟩,⟨Z3300,Z7510,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7848,(R u1 Z41 1)⟩,⟨Z913,Z5374,Z913,Z913⟩,⟨Z1642,Z6728,Z1642,Z1642⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7121 u71 71) u108 108),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3883,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1138,Z5572,Z1138,Z1138⟩,⟨(R u37 Z1972 37),(R (R Z6813 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),(R Z7275 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z608,Z4470,Z608,Z608⟩,⟨(R u27 Z1363 27),Z5954,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2245,Z6926,Z2245,Z2245⟩,⟨Z3180,(R (R Z7412 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z723,Z5022,Z723,Z723⟩,⟨Z1516,(R Z6166 u71 71),Z1516,Z1516⟩,⟨Z2436,Z7034,Z2436,Z2436⟩,⟨Z3352,(R (R Z7575 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,Z5402,Z934,Z934⟩,⟨(R u98 Z1754 98),(R Z6747 u71 71),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2777 u56 56),(R Z7161 u71 71),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,⟨(R (R Z1195 u71 71) u85 85),Z5709,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2093 121),Z6853,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),Z7309,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨(R u91 Z1391 91),Z6022,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z6947,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3211,Z7439,Z3211,Z3211⟩⟩,⟨⟨(R Z772 u71 71),Z5091,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1539,(R Z6324 u108 108),Z1539,Z1539⟩,⟨(R u104 Z2469 104),(R Z7053 u71 71),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3413,(R (R (R Z7615 u21 21) u85 85) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u52 Z1005 52),Z5443,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1814 u97 97),Z6768,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u120 Z2833 120),Z7187,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z510,Z4214,Z510,Z510⟩,⟨Z1229,Z5763,Z1229,Z1229⟩,⟨Z2170,(R Z6884 u71 71),Z2170,Z2170⟩,⟨(R u52 Z3066 52),Z7341,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z687,Z4723,Z687,Z687⟩,⟨(R u91 Z1423 91),(R Z6076 u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,(R (R Z6970 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3268,Z7482,Z3268,Z3268⟩⟩,⟨⟨Z793,Z5184,Z793,Z793⟩,⟨(R u27 Z1559 27),(R (R Z6406 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2554 52),(R Z7073 u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3460,Z7654,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7789,(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z5335,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,(R Z6713 u71 71),Z1621,Z1621⟩,⟨(R u52 Z2650 52),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u8 Z355 8),Z3863,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1110,Z5508,Z1110,Z1110⟩,⟨(R u101 Z1897 101),Z6795,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2930 121),(R (R Z7226 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z580,Z4362,Z580,Z580⟩,⟨Z1329,Z5820,Z1329,Z1329⟩,⟨Z2232,Z6911,Z2232,Z2232⟩,⟨(R u121 Z3143 121),Z7395,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z711,Z4985,Z711,Z711⟩,⟨Z1504,(R Z6134 u71 71),Z1504,Z1504⟩,⟨Z2414,(R Z7016 u108 108),Z2414,Z2414⟩,⟨(R u120 Z3307 120),Z7520,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z5379,Z920,Z920⟩,⟨Z1648,(R Z6732 u71 71),Z1648,Z1648⟩,⟨(R u37 Z2708 37),(R Z7139 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1142 u85 85),Z5587,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6820,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2946,Z7284,Z2946,Z2946⟩⟩,⟨⟨(R Z616 u108 108),Z4506,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1378 91),(R Z5959 u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z6932,Z2276,Z2276⟩,⟨Z3187,(R (R Z7418 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z733,Z5036,Z733,Z733⟩,⟨Z1527,Z6248,Z1527,Z1527⟩,⟨Z2442,(R Z7038 u71 71),Z2442,Z2442⟩,⟨Z3373,(R (R (R Z7581 u21 21) u85 85) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3754,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z964 91),Z5415,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6751 u21 21) u85 85),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u120 Z2781 120),(R Z7166 u71 71),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z496,Z4146,Z496,Z496⟩,⟨(R Z1199 u71 71),Z5716,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2106 121),(R Z6866 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z675,Z4630,Z675,Z675⟩,⟨(R u27 Z1395 27),Z6042,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z6954,Z2345,Z2345⟩,⟨Z3237,Z7458,Z3237,Z3237⟩⟩,⟨⟨Z777,Z5117,Z777,Z777⟩,⟨Z1543,Z6338,Z1543,Z1543⟩,⟨(R u104 Z2476 104),(R Z7057 u71 71),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3420,(R (R Z7620 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1021,Z5463,Z1021,Z1021⟩,⟨(R u52 Z1826 52),Z6774,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u120 Z2839 120),(R Z7195 u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4242,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u120 Z1236 120),Z5771,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2179,(R (R (R Z6888 u21 21) u71 71) u85 85),Z2179,Z2179⟩,⟨Z3075,Z7351,Z3075,Z3075⟩⟩,⟨⟨Z691,Z4911,Z691,Z691⟩,⟨(R u91 Z1427 91),Z6090,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u102 102),Z6976,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3276,(R (R Z7490 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u8 Z797 8),Z5247,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1566 27),(R (R Z6442 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2586 98),(R Z7079 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3493,(R Z7667 u108 108),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,Z7675,(R u1 Z7 1)⟩,⟨Z810,Z5276,Z810,Z810⟩,⟨(R u91 Z1584 91),Z6512,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2597 52),(R Z7084 u71 71),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1036,Z5472,Z1036,Z1036⟩,⟨(R u98 Z1848 98),(R (R Z6780 u21 21) u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7203,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4286,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),Z5778,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2219 u108 108),(R Z6896 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7369,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z699,Z4926,Z699,Z699⟩,⟨Z1470,(R Z6106 u71 71),Z1470,Z1470⟩,⟨Z2385,Z6983,Z2385,Z2385⟩,⟨(R Z3290 u56 56),(R (R Z7498 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7821 u108 108),(R u65 Z29 65)⟩,⟨Z896,Z5350,Z896,Z896⟩,⟨Z1629,(R (R Z6718 u21 21) u85 85),Z1629,Z1629⟩,⟨(R u52 Z2661 52),(R Z7109 u71 71),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u8 Z364 8),Z3874,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1115,Z5537,Z1115,Z1115⟩,⟨(R u37 Z1913 37),Z6804,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2935 121),Z7236,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z590,Z4414,Z590,Z590⟩,⟨Z1350,Z5845,Z1350,Z1350⟩,⟨Z2238,Z6917,Z2238,Z2238⟩,⟨Z3158,Z7402,Z3158,Z3158⟩⟩,⟨⟨Z716,Z5013,Z716,Z716⟩,⟨Z1509,(R Z6150 u71 71),Z1509,Z1509⟩,⟨Z2429,Z7022,Z2429,Z2429⟩,⟨Z3326,Z7558,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z5387,Z926,Z926⟩,⟨Z1654,(R Z6737 u71 71),Z1654,Z1654⟩,⟨(R u101 Z2740 101),(R (R Z7152 u71 71) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z475,Z4082,Z475,Z475⟩,⟨Z1147,Z5635,Z1147,Z1147⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6827,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u57 Z2951 57),Z7295,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z645,Z4550,Z645,Z645⟩,⟨(R u91 Z1383 91),Z5981,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),(R Z6939 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3203,Z7425,Z3203,Z3203⟩⟩,⟨⟨Z751,Z5055,Z751,Z751⟩,⟨Z1532,(R (R Z6298 u21 21) u85 85),Z1532,Z1532⟩,⟨(R Z2457 u40 40),(R Z7044 u71 71),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3382,(R (R (R Z7598 u21 21) u85 85) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3762,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u91 Z977 91),Z5428,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1787,Z6759,Z1787,Z1787⟩,⟨Z2806,(R (R Z7175 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z501,Z4178,Z501,Z501⟩,⟨Z1206,Z5737,Z1206,Z1206⟩,⟨Z2130,Z6872,Z2130,Z2130⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7331 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,Z4670,Z680,Z680⟩,⟨(R u27 Z1400 27),Z6056,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2353,(R (R Z6960 u21 21) u85 85),Z2353,Z2353⟩,⟨Z3259,(R Z7471 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z784,Z5154,Z784,Z784⟩,⟨Z1548,(R (R Z6350 u21 21) u85 85),Z1548,Z1548⟩,⟨(R u121 Z2519 121),(R Z7065 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3441,(R (R Z7630 u21 21) u85 85),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,Z7685,(R u1 Z15 1)⟩,⟨Z819,Z5320,Z819,Z819⟩,⟨(R u91 Z1591 91),(R Z6636 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R Z7092 u71 71),Z2639,Z2639⟩⟩,⟨⟨(R Z294 u72 72),Z3835,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1040 u116 116),Z5489,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1875 37),(R Z6786 u108 108),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2900 120),(R (R Z7215 u21 21) u85 85),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4322,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5786,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2225,Z6902,Z2225,Z2225⟩,⟨(R u57 Z3112 57),(R Z7382 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z703,Z4939,Z703,Z703⟩,⟨Z1496,(R Z6114 u71 71),Z1496,Z1496⟩,⟨Z2394,Z6990,Z2394,Z2394⟩,⟨(R u120 Z3295 120),(R Z7505 u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7842,(R u1 Z37 1)⟩,⟨Z908,Z5370,Z908,Z908⟩,⟨Z1634,(R Z6724 u108 108),Z1634,Z1634⟩,⟨(R (R u52 Z2668 52) u56 56),(R Z7115 u71 71),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z3880,(R (R u8 Z377 8) u40 40),(R (R u8 Z377 8) u40 40)⟩,⟨Z1135,Z5548,Z1135,Z1135⟩,⟨(R u37 Z1969 37),(R (R Z6809 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),Z7263,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z602,Z4446,Z602,Z602⟩,⟨Z1356,Z5854,Z1356,Z1356⟩,⟨Z2242,Z6921,Z2242,Z2242⟩,⟨Z3173,Z7409,Z3173,Z3173⟩⟩,⟨⟨Z720,Z5018,Z720,Z720⟩,⟨Z1513,(R Z6159 u71 71),Z1513,Z1513⟩,⟨Z2433,Z7028,Z2433,Z2433⟩,⟨Z3339,(R (R (R Z7571 u21 21) u85 85) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z931,Z5398,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6743 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2774 u56 56),(R (R Z7157 u71 71) u108 108),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z482,Z4102,Z482,Z482⟩,⟨Z1168,Z5671,Z1168,Z1168⟩,⟨Z2064,(R Z6849 u108 108),Z2064,Z2064⟩,⟨(R u121 Z2973 121),Z7306,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z668,Z4586,Z668,Z668⟩,⟨(R u91 Z1388 91),Z5986,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z6944,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3208,Z7432,Z3208,Z3208⟩⟩,⟨⟨Z760,Z5085,Z760,Z760⟩,⟨Z1536,Z6308,Z1536,Z1536⟩,⟨(R u104 Z2463 104),(R Z7050 u71 71),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3395,(R (R Z7604 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3795,Z187,Z187⟩,⟨Z989,Z5435,Z989,Z989⟩,⟨Z1811,Z6765,Z1811,Z1811⟩,⟨(R Z2829 u56 56),(R Z7181 u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z507,Z4202,Z507,Z507⟩,⟨(R u8 Z1213 8),Z5750,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u98 Z2161 98),Z6877,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7337,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z684,Z4690,Z684,Z684⟩,⟨(R u27 Z1404 27),Z6068,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2358,(R (R Z6966 u21 21) u85 85),Z2358,Z2358⟩,⟨Z3264,Z7478,Z3264,Z3264⟩⟩,⟨⟨(R u8 Z788 8),Z5176,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1553,Z6394,Z1553,Z1553⟩,⟨Z2541,(R (R (R Z7069 u21 21) u71 71) u85 85),Z2541,Z2541⟩,⟨Z3449,Z7637,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7776 u108 108),(R u65 Z19 65)⟩,⟨(R Z827 u72 72),Z5330,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z6702,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),(R (R (R Z7096 u21 21) u71 71) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u8 Z308 8),Z3859,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1107,Z5502,Z1107,Z1107⟩,⟨(R u37 Z1888 37),Z6791,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u57 Z2915 57),(R (R Z7221 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z569,Z4342,Z569,Z569⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5793,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2229,Z6906,Z2229,Z2229⟩,⟨(R u121 Z3137 121),Z7389,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z708,Z4959,Z708,Z708⟩,⟨Z1501,(R Z6126 u71 71),Z1501,Z1501⟩,⟨Z2406,Z7006,Z2406,Z2406⟩,⟨(R u120 Z3301 120),Z7513,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7852,(R u1 Z43 1)⟩,⟨Z914,Z5375,Z914,Z914⟩,⟨Z1643,Z6729,Z1643,Z1643⟩,⟨Z2700,(R Z7126 u71 71),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3888,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1139,Z5574,Z1139,Z1139⟩,⟨(R u37 Z1973 37),(R (R Z6815 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),(R Z7276 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4486,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1365 27),Z5956,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2247,Z6927,Z2247,Z2247⟩,⟨Z3181,(R (R Z7414 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z724,Z5026,Z724,Z724⟩,⟨Z1517,(R Z6168 u71 71),Z1517,Z1517⟩,⟨Z2438,Z7035,Z2438,Z2438⟩,⟨Z3357,(R (R Z7576 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3750,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z935,Z5403,Z935,Z935⟩,⟨(R u98 Z1758 98),Z6748,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2778,(R Z7162 u71 71),Z2778,Z2778⟩⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,⟨(R Z1196 u85 85),Z5710,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2096 121),Z6855,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2977 121),Z7318,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z672,Z4610,Z672,Z672⟩,⟨(R u91 Z1392 91),Z6026,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,Z6948,Z2325,Z2325⟩,⟨Z3219,Z7442,Z3219,Z3219⟩⟩,⟨⟨(R Z774 u71 71),Z5104,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1540,Z6328,Z1540,Z1540⟩,⟨(R u104 Z2470 104),(R Z7054 u71 71),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3415,(R (R (R Z7616 u21 21) u85 85) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z191,Z3811,Z191,Z191⟩,⟨(R u52 Z1008 52),Z5452,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1815 u97 97),Z6770,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u120 Z2834 120),Z7190,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z511,Z4222,Z511,Z511⟩,⟨(R u120 Z1231 120),Z5765,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2171,(R Z6885 u71 71),Z2171,Z2171⟩,⟨(R u52 Z3069 52),Z7342,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z688,Z4726,Z688,Z688⟩,⟨(R u91 Z1424 91),Z6078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,Z6971,Z2371,Z2371⟩,⟨Z3270,Z7487,Z3270,Z3270⟩⟩,⟨⟨(R u8 Z794 8),Z5191,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1560 27),(R (R Z6414 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2573 98),(R (R Z7075 u71 71) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3462,Z7655,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7790,(R u65 Z24 65)⟩,⟨(R u65 Z866 65),Z5337,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1622,Z6714,Z1622,Z1622⟩,⟨(R u52 Z2651 52),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u8 Z356 8),Z3864,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1111,Z5510,Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z6797,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2931 121),Z7229,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z583,Z4366,Z583,Z583⟩,⟨Z1330,Z5829,Z1330,Z1330⟩,⟨Z2233,Z6912,Z2233,Z2233⟩,⟨(R u121 Z3144 121),Z7396,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z712,Z4986,Z712,Z712⟩,⟨Z1505,(R Z6136 u71 71),Z1505,Z1505⟩,⟨Z2415,(R Z7017 u108 108),Z2415,Z2415⟩,⟨(R u120 Z3308 120),Z7533,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3668,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z922,Z5380,Z922,Z922⟩,⟨Z1649,(R Z6733 u71 71),Z1649,Z1649⟩,⟨(R u101 Z2729 101),(R Z7140 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,⟨(R Z1143 u85 85),Z5591,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6822 u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2947 57),Z7285,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4526,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1379 91),Z5970,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),(R (R Z6933 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,(R (R Z7420 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z734,Z5037,Z734,Z734⟩,⟨Z1528,Z6258,Z1528,Z1528⟩,⟨Z2447,(R Z7039 u71 71),Z2447,Z2447⟩,⟨Z3375,(R (R Z7582 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3756,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z967 91),Z5417,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6752,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u120 Z2790 120),(R Z7170 u71 71),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,⟨(R (R Z1200 u71 71) u85 85),Z5725,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2112 u97 97),(R Z6867 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2981 121),(R (R (R Z7325 u21 21) u85 85) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z676,Z4646,Z676,Z676⟩,⟨(R u27 Z1396 27),Z6044,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z6956,Z2348,Z2348⟩,⟨Z3240,Z7459,Z3240,Z3240⟩⟩,⟨⟨(R u8 Z779 8),Z5127,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1544,Z6340,Z1544,Z1544⟩,⟨Z2477,(R Z7059 u71 71),Z2477,Z2477⟩,⟨Z3432,(R (R Z7622 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3817,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,Z5465,Z1026,Z1026⟩,⟨Z1827,Z6776,Z1827,Z1827⟩,⟨(R u120 Z2840 120),Z7196,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4246,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1238,Z5772,Z1238,Z1238⟩,⟨Z2188,(R Z6889 u71 71),Z2188,Z2188⟩,⟨(R (R Z3099 u108 108) u116 116),Z7364,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z692,Z4913,Z692,Z692⟩,⟨(R u91 Z1428 91),Z6092,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2379 u102 102),Z6977,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3277,(R (R Z7492 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z804,Z5266,Z804,Z804⟩,⟨(R u27 Z1570 27),(R (R Z6446 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2587 98),(R Z7080 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3495,(R Z7668 u108 108),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7676,(R u1 Z9 1)⟩,⟨Z813,Z5285,Z813,Z813⟩,⟨(R u91 Z1585 91),Z6526,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2600 52),(R Z7086 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R Z1037 u116 116),Z5474,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u104 Z1851 104),Z6781,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2894 120),Z7204,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4290,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5780,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),(R Z6898 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3105,(R Z7377 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z700,Z4927,Z700,Z700⟩,⟨Z1476,(R Z6108 u71 71),Z1476,Z1476⟩,⟨Z2388,(R Z6985 u108 108),Z2388,Z2388⟩,⟨Z3291,(R (R Z7500 u21 21) u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7822 u108 108),(R u65 Z31 65)⟩,⟨Z898,Z5360,Z898,Z898⟩,⟨Z1630,Z6719,Z1630,Z1630⟩,⟨(R u52 Z2662 52),(R (R Z7111 u71 71) u108 108),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u8 Z365 8),Z3875,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1116 u21 21),Z5540,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1914 37),Z6805,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u121 Z2936 121),Z7242,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z591,Z4415,Z591,Z591⟩,⟨Z1352,Z5850,Z1352,Z1352⟩,⟨Z2239,Z6918,Z2239,Z2239⟩,⟨Z3161,Z7405,Z3161,Z3161⟩⟩,⟨⟨Z717,Z5014,Z717,Z717⟩,⟨Z1510,(R Z6152 u71 71),Z1510,Z1510⟩,⟨Z2430,Z7024,Z2430,Z2430⟩,⟨Z3327,Z7560,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3730,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z927,Z5390,Z927,Z927⟩,⟨Z1656,(R Z6739 u71 71),Z1656,Z1656⟩,⟨(R Z2748 u85 85),(R (R Z7153 u71 71) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,⟨Z1148,Z5636,Z1148,Z1148⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6830,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u57 Z2952 57),Z7296,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z647,Z4566,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5982,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),Z6940,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3204,(R Z7427 u108 108),Z3204,Z3204⟩⟩,⟨⟨Z753,Z5078,Z753,Z753⟩,⟨Z1533,Z6302,Z1533,Z1533⟩,⟨(R Z2459 u40 40),(R (R Z7046 u71 71) u108 108),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3384,(R (R Z7599 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z165,Z3763,Z165,Z165⟩,⟨(R u91 Z980 91),Z5429,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,Z6761,Z1788,Z1788⟩,⟨Z2817,Z7176,Z2817,Z2817⟩⟩,⟨⟨Z504,Z4182,Z504,Z504⟩,⟨(R u8 Z1207 8),Z5741,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u98 Z2148 98),Z6873,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7332,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z681,Z4674,Z681,Z681⟩,⟨(R u27 Z1401 27),Z6058,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2354,(R (R Z6962 u21 21) u85 85),Z2354,Z2354⟩,⟨Z3260,(R Z7472 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u8 Z785 8),Z5156,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1549,Z6358,Z1549,Z1549⟩,⟨(R u121 Z2523 121),(R Z7066 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3443,(R (R Z7631 u21 21) u85 85),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z7699,(R u1 Z16 1)⟩,⟨Z822,Z5321,Z822,Z822⟩,⟨(R u91 Z1592 91),(R Z6642 u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),(R Z7093 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3837,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1041 u116 116),Z5491,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1876 37),Z6787,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z7216 u21 21) u85 85),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4326,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5787,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2226,Z6903,Z2226,Z2226⟩,⟨(R u57 Z3118 57),Z7383,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z704,Z4942,Z704,Z704⟩,⟨(R Z1498 u85 85),(R (R (R Z6118 u21 21) u71 71) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,(R Z7002 u108 108),Z2401,Z2401⟩,⟨(R u120 Z3298 120),Z7507,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z7846,(R u1 Z38 1)⟩,⟨Z909,Z5371,Z909,Z909⟩,⟨Z1635,Z6725,Z1635,Z1635⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7116 u71 71),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z3881,(R (R u8 Z379 8) u40 40),(R (R u8 Z379 8) u40 40)⟩,⟨Z1136,Z5550,Z1136,Z1136⟩,⟨(R u37 Z1970 37),(R (R (R Z6811 u21 21) u85 85) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),Z7264,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z603,Z4458,Z603,Z603⟩,⟨Z1357,Z5866,Z1357,Z1357⟩,⟨Z2243,Z6923,Z2243,Z2243⟩,⟨Z3174,Z7410,Z3174,Z3174⟩⟩,⟨⟨Z721,Z5020,Z721,Z721⟩,⟨Z1514,(R Z6160 u71 71),Z1514,Z1514⟩,⟨Z2434,Z7029,Z2434,Z2434⟩,⟨Z3341,(R (R Z7572 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,Z5400,Z932,Z932⟩,⟨(R u98 Z1752 98),(R Z6745 u71 71),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2775 u56 56),(R Z7158 u71 71),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z484,Z4110,Z484,Z484⟩,⟨(R Z1169 u21 21),Z5691,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u57 Z2067 57),Z6850,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,Z4587,Z669,Z669⟩,⟨(R u91 Z1389 91),(R Z6002 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z6945,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3209,Z7435,Z3209,Z3209⟩⟩,⟨⟨Z766,Z5089,Z766,Z766⟩,⟨Z1537,Z6314,Z1537,Z1537⟩,⟨Z2464,(R Z7051 u71 71),Z2464,Z2464⟩,⟨Z3399,(R (R (R Z7612 u21 21) u85 85) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3799,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1001,Z5438,Z1001,Z1001⟩,⟨(R Z1812 u97 97),(R (R Z6766 u21 21) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2830 u56 56),Z7182,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z508,Z4206,Z508,Z508⟩,⟨(R u8 Z1215 8),Z5760,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u98 Z2163 98),Z6882,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7338,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z685,Z4698,Z685,Z685⟩,⟨(R u91 Z1421 91),(R Z6073 u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,(R (R Z6968 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3265,Z7480,Z3265,Z3265⟩⟩,⟨⟨Z789,Z5178,Z789,Z789⟩,⟨(R u27 Z1554 27),(R (R Z6402 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2542 52),(R Z7070 u71 71),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3452,Z7640,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7779 u108 108),(R u65 Z20 65)⟩,⟨(R Z828 u72 72),Z5333,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z6704,Z1606,Z1606⟩,⟨Z2646,(R (R (R Z7098 u21 21) u71 71) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z326,Z3860,Z326,Z326⟩,⟨Z1108,Z5506,Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z6792,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2918 57),(R (R Z7222 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z576,Z4346,Z576,Z576⟩,⟨Z1307,Z5799,Z1307,Z1307⟩,⟨Z2230,Z6908,Z2230,Z2230⟩,⟨(R u121 Z3138 121),Z7390,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z709,Z4963,Z709,Z709⟩,⟨Z1502,(R Z6128 u71 71),Z1502,Z1502⟩,⟨Z2407,Z7007,Z2407,Z2407⟩,⟨(R u120 Z3304 120),Z7516,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z916,Z5376,Z916,Z916⟩,⟨Z1644,Z6730,Z1644,Z1644⟩,⟨(R u37 Z2703 37),(R Z7127 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3891,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1140,Z5578,Z1140,Z1140⟩,⟨(R u37 Z1974 37),(R (R Z6816 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2944 121),Z7281,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4490,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1372 27),(R Z5957 u71 71),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2248,Z6929,Z2248,Z2248⟩,⟨Z3182,(R (R (R Z7416 u21 21) u85 85) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z726,Z5029,Z726,Z726⟩,⟨Z1519,Z6190,Z1519,Z1519⟩,⟨Z2439,Z7036,Z2439,Z2439⟩,⟨Z3359,(R (R Z7577 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3752,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z5405,Z936,Z936⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6749,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2779 u56 56),(R Z7164 u71 71),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z492,Z4134,Z492,Z492⟩,⟨(R (R Z1197 u71 71) u85 85),Z5714,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2100 121),(R Z6863 u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2978 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z673,Z4622,Z673,Z673⟩,⟨(R u91 Z1393 91),(R Z6030 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z6950,Z2329,Z2329⟩,⟨Z3233,(R Z7454 u108 108),Z3233,Z3233⟩⟩,⟨⟨(R Z775 u71 71),Z5115,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1541,Z6330,Z1541,Z1541⟩,⟨Z2471,(R (R (R Z7055 u21 21) u71 71) u85 85),Z2471,Z2471⟩,⟨Z3417,(R (R (R Z7617 u21 21) u85 85) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3813,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1010,Z5461,Z1010,Z1010⟩,⟨(R Z1817 u97 97),(R Z6772 u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u120 Z2836 120),Z7191,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z512,Z4226,Z512,Z512⟩,⟨Z1232,Z5767,Z1232,Z1232⟩,⟨Z2175,(R Z6886 u71 71),Z2175,Z2175⟩,⟨(R u52 Z3070 52),Z7344,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z689,Z4727,Z689,Z689⟩,⟨(R u91 Z1425 91),Z6080,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,Z6973,Z2374,Z2374⟩,⟨Z3271,Z7488,Z3271,Z3271⟩⟩,⟨⟨(R u8 Z795 8),Z5220,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1564 27),(R (R Z6438 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2577 98),(R Z7076 u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3463,Z7657,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z7794,(R u65 Z25 65)⟩,⟨(R Z878 u85 85),Z5339,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1626,Z6715,Z1626,Z1626⟩,⟨(R u52 Z2655 52),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u8 Z358 8),Z3866,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1112,Z5516,Z1112,Z1112⟩,⟨(R u101 Z1902 101),(R Z6799 u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2932 121),(R Z7231 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z586,Z4394,Z586,Z586⟩,⟨Z1332,Z5837,Z1332,Z1332⟩,⟨Z2234,Z6914,Z2234,Z2234⟩,⟨(R u121 Z3149 121),Z7397,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z713,Z5000,Z713,Z713⟩,⟨Z1506,(R (R Z6142 u71 71) u108 108),Z1506,Z1506⟩,⟨Z2418,(R Z7019 u108 108),Z2418,Z2418⟩,⟨Z3309,Z7537,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,Z5381,Z923,Z923⟩,⟨Z1651,(R Z6734 u71 71),Z1651,Z1651⟩,⟨(R u101 Z2732 101),(R Z7142 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,⟨(R Z1144 u85 85),Z5601,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1995 101),Z6823,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2948 57),Z7286,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,Z4530,Z618,Z618⟩,⟨(R u91 Z1380 91),Z5972,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z6934,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3199,(R (R Z7421 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z739,Z5039,Z739,Z739⟩,⟨Z1529,Z6270,Z1529,Z1529⟩,⟨Z2448,(R (R (R Z7040 u21 21) u71 71) u85 85),Z2448,Z2448⟩,⟨Z3376,(R (R Z7583 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨(R u91 Z970 91),Z5421,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6753,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u120 Z2792 120),(R Z7171 u71 71),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,⟨Z1201,Z5729,Z1201,Z1201⟩,⟨Z2117,(R Z6868 u108 108),Z2117,Z2117⟩,⟨(R u121 Z2982 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z677,Z4650,Z677,Z677⟩,⟨(R u27 Z1397 27),(R (R Z6050 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2350,Z6957,Z2350,Z2350⟩,⟨Z3251,Z7460,Z3251,Z3251⟩⟩,⟨⟨Z780,Z5149,Z780,Z780⟩,⟨Z1545,Z6342,Z1545,Z1545⟩,⟨(R u104 Z2481 104),(R (R Z7061 u71 71) u108 108),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3433,(R (R Z7624 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3818,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,Z5466,Z1027,Z1027⟩,⟨(R u52 Z1828 52),Z6777,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u120 Z2841 120),Z7197,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4250,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u120 Z1240 120),Z5773,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2193,(R Z6892 u71 71),Z2193,Z2193⟩,⟨(R Z3100 u116 116),Z7365,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z694,Z4914,Z694,Z694⟩,⟨(R u91 Z1429 91),Z6094,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2380 u102 102),Z6979,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3280,(R (R (R Z7494 u21 21) u85 85) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z806,Z5269,Z806,Z806⟩,⟨(R u27 Z1571 27),Z6452,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),(R Z7081 u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3496,(R Z7670 u108 108),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3564,Z7679,(R u1 Z11 1)⟩,⟨Z815,Z5295,Z815,Z815⟩,⟨(R u91 Z1586 91),(R Z6574 u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2601 52),(R (R Z7088 u71 71) u108 108),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u8 Z261 8),Z3830,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1038 u116 116),Z5478,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z6782,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7206,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4314,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5781,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),(R Z6900 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3106 57),(R Z7378 u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z701,Z4930,Z701,Z701⟩,⟨(R Z1494 u85 85),(R Z6110 u71 71),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,Z6986,Z2389,Z2389⟩,⟨Z3293,Z7501,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3642,(R Z7830 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨Z901,Z5361,Z901,Z901⟩,⟨Z1631,Z6720,Z1631,Z1631⟩,⟨(R u52 Z2663 52),(R Z7112 u71 71),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u8 Z367 8),Z3876,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1132,Z5545,Z1132,Z1132⟩,⟨(R u37 Z1915 37),(R (R Z6806 u21 21) u85 85),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z2937 121),Z7259,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z593,Z4418,Z593,Z593⟩,⟨Z1354,Z5851,Z1354,Z1354⟩,⟨Z2240,(R (R Z6919 u21 21) u85 85),Z2240,Z2240⟩,⟨Z3170,Z7406,Z3170,Z3170⟩⟩,⟨⟨Z718,Z5015,Z718,Z718⟩,⟨Z1511,(R Z6157 u71 71),Z1511,Z1511⟩,⟨Z2431,Z7025,Z2431,Z2431⟩,⟨Z3331,(R (R Z7567 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3742,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z929,Z5394,Z929,Z929⟩,⟨Z1657,(R (R Z6741 u71 71) u108 108),Z1657,Z1657⟩,⟨Z2753,(R (R Z7155 u71 71) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z480,Z4094,Z480,Z480⟩,⟨Z1158,Z5656,Z1158,Z1158⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6832 u108 108),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2953 57),(R Z7300 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z665,Z4570,Z665,Z665⟩,⟨(R u91 Z1385 91),Z5983,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z6941,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3205,Z7428,Z3205,Z3205⟩⟩,⟨⟨Z754,Z5082,Z754,Z754⟩,⟨Z1534,Z6304,Z1534,Z1534⟩,⟨(R Z2460 u40 40),(R Z7047 u71 71),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3390,(R (R Z7602 u21 21) u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨(R u91 Z982 91),Z5431,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z6762,Z1799,Z1799⟩,⟨Z2824,Z7177,Z2824,Z2824⟩⟩,⟨⟨Z505,Z4186,Z505,Z505⟩,⟨(R u8 Z1209 8),Z5744,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u98 Z2152 98),Z6875,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7334,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z682,Z4682,Z682,Z682⟩,⟨(R u27 Z1402 27),Z6060,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2355,(R (R (R Z6964 u21 21) u85 85) u108 108),Z2355,Z2355⟩,⟨Z3262,(R Z7473 u108 108),Z3262,Z3262⟩⟩,⟨⟨(R u8 Z786 8),Z5169,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1550,(R Z6374 u108 108),Z1550,Z1550⟩,⟨(R u121 Z2529 121),(R Z7067 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3445,(R (R Z7632 u21 21) u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,Z7703,(R u1 Z17 1)⟩,⟨(R Z824 u72 72),Z5327,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),(R Z6646 u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),(R Z7094 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3854,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1095,Z5500,Z1095,Z1095⟩,⟨(R u37 Z1883 37),Z6788,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z7218 u21 21) u85 85),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z560,Z4334,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5788,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2227,(R (R Z6904 u21 21) u85 85),Z2227,Z2227⟩,⟨(R u121 Z3132 121),Z7386,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z705,Z4945,Z705,Z705⟩,⟨(R Z1499 u85 85),(R Z6122 u71 71),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z7003,Z2403,Z2403⟩,⟨(R u120 Z3299 120),Z7509,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7847,(R u1 Z40 1)⟩,⟨Z911,Z5372,Z911,Z911⟩,⟨Z1640,Z6726,Z1640,Z1640⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z7119 u71 71),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3882,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1137,Z5569,Z1137,Z1137⟩,⟨(R u37 Z1971 37),(R (R Z6812 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),(R Z7272 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z605,Z4462,Z605,Z605⟩,⟨Z1358,Z5872,Z1358,Z1358⟩,⟨Z2244,(R Z6925 u108 108),Z2244,Z2244⟩,⟨Z3178,(R (R Z7411 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z722,Z5021,Z722,Z722⟩,⟨Z1515,(R Z6162 u71 71),Z1515,Z1515⟩,⟨Z2435,Z7030,Z2435,Z2435⟩,⟨Z3351,(R (R Z7573 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,Z5401,Z933,Z933⟩,⟨(R u98 Z1753 98),(R Z6746 u71 71),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2776 u56 56),(R Z7160 u71 71),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z485,Z4114,Z485,Z485⟩,⟨Z1181,Z5705,Z1181,Z1181⟩,⟨(R u57 Z2076 57),Z6851,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2975 121),Z7308,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z670,Z4594,Z670,Z670⟩,⟨(R u91 Z1390 91),Z6018,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),(R (R Z6946 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3210,Z7438,Z3210,Z3210⟩⟩,⟨⟨(R Z771 u71 71),Z5090,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1538,(R Z6322 u108 108),Z1538,Z1538⟩,⟨Z2465,(R Z7052 u71 71),Z2465,Z2465⟩,⟨Z3412,(R (R (R Z7613 u21 21) u85 85) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3800,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u52 Z1002 52),Z5441,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1813 u97 97),Z6767,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2831 u56 56),Z7186,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z509,Z4210,Z509,Z509⟩,⟨(R u8 Z1218 8),Z5761,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2166 u108 108),Z6883,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3052,Z7340,Z3052,Z3052⟩⟩,⟨⟨Z686,Z4722,Z686,Z686⟩,⟨(R u91 Z1422 91),(R Z6074 u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,(R (R Z6969 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3267,Z7481,Z3267,Z3267⟩⟩,⟨⟨(R u8 Z791 8),Z5180,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1558 27),(R (R Z6404 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2552 52),(R Z7071 u71 71),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3456,(R Z7653 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7785,(R u65 Z21 65)⟩,⟨(R Z829 u72 72),Z5334,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,Z6710,Z1620,Z1620⟩,⟨(R u52 Z2649 52),(R (R (R (R Z7100 u21 21) u71 71) u85 85) u108 108),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u8 Z354 8),Z3861,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1109,Z5507,Z1109,Z1109⟩,⟨(R u101 Z1896 101),(R (R Z6793 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),(R (R Z7225 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z578,Z4358,Z578,Z578⟩,⟨Z1324,Z5818,Z1324,Z1324⟩,⟨Z2231,(R Z6910 u108 108),Z2231,Z2231⟩,⟨(R u121 Z3142 121),Z7391,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z710,Z4981,Z710,Z710⟩,⟨Z1503,(R Z6133 u71 71),Z1503,Z1503⟩,⟨Z2412,Z7008,Z2412,Z2412⟩,⟨(R u120 Z3305 120),Z7519,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z918,Z5377,Z918,Z918⟩,⟨Z1646,(R Z6731 u71 71),Z1646,Z1646⟩,⟨(R u37 Z2706 37),(R (R Z7138 u71 71) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3935,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1141,Z5579,Z1141,Z1141⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6817 u21 21) u85 85),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2945 121),Z7282,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4502,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1377 27),(R Z5958 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2249,Z6931,Z2249,Z2249⟩,⟨Z3184,(R (R Z7417 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z728,Z5033,Z728,Z728⟩,⟨Z1520,Z6192,Z1520,Z1520⟩,⟨Z2441,(R Z7037 u71 71),Z2441,Z2441⟩,⟨Z3372,(R (R Z7579 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3753,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),Z5409,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6750,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u120 Z2780 120),(R Z7165 u71 71),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z495,Z4142,Z495,Z495⟩,⟨(R (R Z1198 u71 71) u85 85),Z5715,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),(R Z6864 u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2979 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z674,Z4626,Z674,Z674⟩,⟨Z1394,(R Z6032 u71 71),Z1394,Z1394⟩,⟨Z2341,(R Z6952 u108 108),Z2341,Z2341⟩,⟨Z3234,Z7455,Z3234,Z3234⟩⟩,⟨⟨(R Z776 u71 71),Z5116,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1542,Z6332,Z1542,Z1542⟩,⟨(R u104 Z2475 104),(R Z7056 u71 71),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3418,(R (R Z7618 u21 21) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3814,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1018,Z5462,Z1018,Z1018⟩,⟨Z1818,Z6773,Z1818,Z1818⟩,⟨(R u120 Z2837 120),Z7193,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4230,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 Z1234 120),Z5769,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2177,(R Z6887 u71 71),Z2177,Z2177⟩,⟨(R u52 Z3072 52),Z7347,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z690,Z4730,Z690,Z690⟩,⟨(R u91 Z1426 91),Z6084,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2376 u102 102),(R Z6975 u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3274,(R (R Z7489 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨Z796,Z5236,Z796,Z796⟩,⟨(R u27 Z1565 27),(R (R Z6441 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2584 98),(R Z7077 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3491,Z7658,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7818 u108 108),(R u65 Z26 65)⟩,⟨Z883,Z5340,Z883,Z883⟩,⟨Z1627,Z6716,Z1627,Z1627⟩,⟨(R u52 Z2656 52),(R (R (R Z7105 u21 21) u71 71) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u8 Z359 8),Z3868,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1113,Z5521,Z1113,Z1113⟩,⟨(R u101 Z1903 101),Z6801,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2933 121),Z7232,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z587,Z4398,Z587,Z587⟩,⟨Z1344,Z5841,Z1344,Z1344⟩,⟨Z2235,Z6915,Z2235,Z2235⟩,⟨(R u121 Z3150 121),(R (R Z7398 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z714,Z5002,Z714,Z714⟩,⟨Z1507,(R (R Z6144 u71 71) u108 108),Z1507,Z1507⟩,⟨Z2424,(R Z7020 u108 108),Z2424,Z2424⟩,⟨(R u120 Z3310 120),Z7538,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z5382,Z924,Z924⟩,⟨Z1652,(R (R (R Z6735 u21 21) u71 71) u85 85),Z1652,Z1652⟩,⟨(R u101 Z2734 101),(R Z7143 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z471,Z4062,Z471,Z471⟩,⟨(R Z1145 u85 85),Z5612,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1996 101),Z6824,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2949 57),Z7292,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4542,Z621,Z621⟩,⟨(R u91 Z1381 91),Z5974,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z6935,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3200,(R (R Z7422 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z745,Z5045,Z745,Z745⟩,⟨Z1530,Z6272,Z1530,Z1530⟩,⟨Z2451,(R Z7041 u71 71),Z2451,Z2451⟩,⟨Z3378,(R (R Z7585 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3758,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z971 91),Z5424,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z6755,Z1765,Z1765⟩,⟨(R u120 Z2794 120),(R Z7172 u71 71),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z499,Z4162,Z499,Z499⟩,⟨Z1203,Z5735,Z1203,Z1203⟩,⟨Z2118,Z6869,Z2118,Z2118⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7329 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z678,Z4662,Z678,Z678⟩,⟨(R u27 Z1398 27),(R (R Z6052 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2351,Z6958,Z2351,Z2351⟩,⟨Z3257,(R Z7468 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u8 Z782 8),Z5150,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1546,Z6346,Z1546,Z1546⟩,⟨(R Z2484 u108 108),(R Z7062 u71 71),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3434,(R (R Z7625 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3820,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,Z5468,Z1029,Z1029⟩,⟨(R u52 Z1838 52),Z6778,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u120 Z2887 120),Z7199,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4254,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 Z1242 120),Z5774,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2207,(R (R Z6894 u71 71) u108 108),Z2207,Z2207⟩,⟨(R Z3101 u108 108),Z7367,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z697,Z4918,Z697,Z697⟩,⟨(R u91 Z1430 91),Z6100,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2381 u102 102),Z6980,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3283,(R (R Z7495 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z807,Z5270,Z807,Z807⟩,⟨(R u27 Z1572 27),(R Z6468 u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,(R (R (R Z7082 u21 21) u71 71) u85 85),Z2594,Z2594⟩,⟨Z3508,(R Z7671 u108 108),Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28744 ok28744)
