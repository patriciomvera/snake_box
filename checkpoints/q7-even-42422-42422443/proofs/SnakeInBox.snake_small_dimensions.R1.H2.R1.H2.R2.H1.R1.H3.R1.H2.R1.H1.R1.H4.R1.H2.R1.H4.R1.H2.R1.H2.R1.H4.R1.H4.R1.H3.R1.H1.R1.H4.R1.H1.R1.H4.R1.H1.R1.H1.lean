import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889394241) (lf 114362363281476) (lf 57349)) (node (lf 6912598055) (lf 107213927350316) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 1135032458745348196) (lf 876635) (lf 876635)) (node (lf 131407277777063) (lf 8707655917696434176020) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1171471) (lf 3457321) (lf 8781713156148537688168) (lf 1171471)) (node (lf 1071961176731410574) (lf 1008922877850550356) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308434414017740820) (lf 98418102239274) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 59930565189677) (lf 8191246166121964421146) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671546503) (lf 3490135) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 7084360459103108497438) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057755) (lf 6493920524759159963662) (lf 68725987057755) (lf 68725987057755)) (node (lf 111830139851395718072385586) (lf 8781587015776552484896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031887) (lf 3539327) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231119024) (lf 864790092018352180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 7674728318260832927758) (lf 17248821471) (lf 17248821471)) (node (lf 17114833147) (lf 13288128554) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335431) (lf 1157564759124410560) (lf 127557308317776) (lf 1335431)) (node (lf 97318121824421) (lf 1135014320159031342) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 806241099852414990) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755017) (lf 8781532965983954173972) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219407) (lf 3424565) (lf 5436219407) (lf 5436219407)) (node (lf 97318524526761) (lf 123158389456992) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038163) (lf 990890336124108848) (lf 14967038163) (lf 14967038163)) (node (lf 138554371817644) (lf 8560027928508030550048) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 12416393365) (lf 3375461) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 8412670147600688250910) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 720654008523685902) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131109) (lf 11006197796) (lf 8121131109) (lf 8121131109))) (node (node (lf 4362346521) (lf 1116999920173121560) (lf 4362346521) (lf 4362346521)) (node (lf 55531042054213) (lf 9372062984415078187066) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 8560280120191559106574) (lf 6913040483) (lf 6913040483)) (node (lf 14020102025498824900700) (lf 1044956066809085994) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 130857722298476) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 954870335869190202) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893165199) (lf 882803943187972116) (lf 13893165199) (lf 13893165199)) (node (lf 128108608659657) (lf 8707583863400931000346) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 138551552344176) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 14764925020) (lf 16711950549) (lf 16711950549)) (node (lf 1144045712696983758) (lf 7305703374689027883040) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 981886983952621714) (lf 3162479) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341807) (lf 9150422822457658785832) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424395685918) (lf 7674584203072756809742) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16443547861) (lf 120957285662756) (lf 16443547861) (lf 16443547861))) (node (node (lf 1008911880453079196) (lf 878307491057238046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7896134315035445444742) (lf 1116998268758130752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162274341) (lf 6493974571253223391252) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023726687) (lf 7674728336952530599984) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 204807) (lf 3424537) (lf 8781713136357328388164) (lf 204807)) (node (lf 61026184060971) (lf 1135012667535679552) (lf 61026184060971) (lf 61026184060971)) (node (lf 5839167571) (lf 891811143248035872) (lf 5839167571) (lf 5839167571)) (node (lf 7315742819) (lf 8117360110635189665818) (lf 7315742819) (lf 7315742819))) (node (node (lf 6641530511650192507012) (lf 3195211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515699) (lf 9298167903037351002136) (lf 1515699) (lf 1515699)) (node (lf 8255152219) (lf 1112518863486812228) (lf 8255152219) (lf 8255152219)) (node (lf 62129722695761) (lf 7305793446681575456800) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52229017165851) (lf 3449251) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862534689) (lf 9298185926231953539112) (lf 70922862534689) (lf 70922862534689)) (node (lf 53332690051105) (lf 7674638246268285353998) (lf 53332690051105) (lf 53332690051105)) (node (lf 13872496543863466164280) (lf 8707800041680603316260) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88253503491431971867082756) (lf 878307491728326696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 9150593983432754987092) (lf 14027399367) (lf 14027399367)) (node (lf 130307497435301) (lf 7674584206371291693076) (lf 130307497435301) (lf 130307497435301)) (node (lf 2105473) (lf 8781587024572645507120) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 70926084087873) (lf 129755526299716) (lf 155655)) (node (lf 15503515811) (lf 878300895061114926) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 1117019159479058534) (lf 1925327) (lf 1925327)) (node (lf 9076870068535266394278) (lf 108861583835156) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43433863536647) (lf 3244331) (lf 43433863536647) (lf 43433863536647)) (node (lf 3288719401) (lf 1135023667417153620) (lf 3288719401) (lf 3288719401)) (node (lf 16443482325) (lf 2023466) (lf 16443482325) (lf 16443482325)) (node (lf 68727060930605) (lf 9445723842328297963546) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 3244381) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 9371756724247253647390) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 8117234003248553295886) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007251) (lf 8781641058972081029152) (lf 2007251) (lf 2007251))) (node (node (lf 7010483411371519295630) (lf 878294296514854936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1153027619828400288) (lf 9150593965840568942644) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490593) (lf 8707745986390446866446) (lf 141302345490593) (lf 141302345490593)) (node (lf 17114816747) (lf 15570108458) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597603) (lf 1157563659344150720) (lf 122060555403356) (lf 1597603)) (node (lf 128104984289445) (lf 900827139937992756) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989319) (lf 936847138313863182) (lf 6375989319) (lf 6375989319)) (node (lf 62129454227529) (lf 8117504222524730900500) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436219425) (lf 3359031) (lf 5436219425) (lf 5436219425)) (node (lf 864788446912544936) (lf 1035953271707844708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430036119) (lf 1044933531652653104) (lf 14430036119) (lf 14430036119)) (node (lf 69826572574823) (lf 792721498568998944) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 32437673631771) (lf 3539301) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 9298167906335885885470) (lf 34638576050203) (lf 34638576050203)) (node (lf 1135030266232520860) (lf 7305631307199385174030) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389566549) (lf 1153011673150603300) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357631641) (lf 878297595318222876) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681079912863791333380) (lf 1008911877164236864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 8707863079980758712334) (lf 15369789603) (lf 15369789603)) (node (lf 141304224719085) (lf 1044957166320730154) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 122887) (lf 3162383) (lf 8560181070686570725444) (lf 122887)) (node (lf 1417261) (lf 107214866874426) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 806241100657721370) (lf 1712209) (lf 1712209)) (node (lf 128108608430249) (lf 8117306067439661121562) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716797751741530132) (lf 1144050657881211000) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711852185) (lf 15839158380) (lf 16711852185) (lf 16711852185)) (node (lf 1144045712428351662) (lf 8560081971703559094304) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129237069845) (lf 3309935) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 9150449844055423057960) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862815) (lf 8781388847497343172622) (lf 140202833862815) (lf 140202833862815)) (node (lf 991351) (lf 130852890460196) (lf 991351) (lf 991351))) (node (node (lf 2617548835) (lf 1008913529518686238) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 9372062987713613070400) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678058756990325784612) (lf 7674566191972782178324) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304358985967) (lf 8707746005082144538672) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 598041) (lf 3195163) (lf 8560280150977884684358) (lf 598041)) (node (lf 61026049810447) (lf 963880284506996808) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698602707) (lf 1044933530578911264) (lf 14698602707) (lf 14698602707)) (node (lf 7449960491) (lf 107762474844186) (lf 7449960491) (lf 7449960491))) (node (node (lf 7822230220957683957892) (lf 3342667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 1143997876692451352) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 1044943977214443590) (lf 14967087323) (lf 14967087323)) (node (lf 62129722499121) (lf 8560172043696106668064) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 52228882915351) (lf 3187075) (lf 52228882915351) (lf 52228882915351)) (node (lf 11806492703664705568800) (lf 1144006672785473576) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313297) (lf 8707655914397899292686) (lf 70925010313297) (lf 70925010313297)) (node (lf 136905641238713) (lf 9445723847825856102436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99517413531813) (lf 1008913530189774888) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 1144031961552912470) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003056068993060733092) (lf 792714901499232276) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70927023841345) (lf 8781641067768174051376) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 548883) (lf 141304358969569) (lf 120959567364166) (lf 548883)) (node (lf 1384489) (lf 954870335063883822) (lf 1384489) (lf 1384489)) (node (lf 128657491869890) (lf 1144052852273938544) (lf 128657491869890) (lf 128657491869890)) (node (lf 1908841) (lf 127553281785876) (lf 1908841) (lf 1908841))) (node (node (lf 113261375774854) (lf 3359023) (lf 113261375774854) (lf 113261375774854)) (node (lf 7583703087) (lf 1035945575126450262) (lf 7583703087) (lf 7583703087)) (node (lf 9003002017000365523092) (lf 135804584968234) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 110016382146554406048989228) (lf 8781713113267584204826) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825410069) (lf 3211615) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 9150422816960100646942) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983196) (lf 8781316789903305113614) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056419) (lf 8781650066171335786528) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843072142) (lf 878307490654584856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 680003) (lf 9150449853951027707962) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 8117459183229922230286) (lf 141302345474257) (lf 141302345474257)) (node (lf 16846119099) (lf 891820483057057834) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 303109) (lf 3260675) (lf 140752253354076) (lf 303109)) (node (lf 8560118009301034123428) (lf 1026927929504596020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989263) (lf 1062947927880466446) (lf 6375989263) (lf 6375989263)) (node (lf 57731139051561) (lf 8781650059574266019860) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1812111379) (lf 3522871) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944616) (lf 1144039658134208579) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711868629) (lf 13289021510) (lf 16711868629) (lf 16711868629)) (node (lf 69826438291503) (lf 990879885126090784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957988797898440714) (lf 3539303) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 137451705688242) (lf 1134993975838375966) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690034775) (lf 8560009904213916385294) (lf 53332690034775) (lf 53332690034775)) (node (lf 7852433461) (lf 7674638258362913259556) (lf 7852433461) (lf 7852433461))) (node (node (lf 123708011454623) (lf 1035935127148740636) (lf 123708011454623) (lf 123708011454623)) (node (lf 954873085387358340) (lf 8486529200181396406336) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8634112179769926238370) (lf 8781713106670514438158) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131228) (lf 114361021104176) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3440913) (lf 8560226106682844512324) (lf 4764852231)) (node (lf 59926672416805) (lf 900827140743299136) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965257) (lf 1044933530176258074) (lf 7583965257) (lf 7583965257)) (node (lf 136904835670185) (lf 891797393312661530) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980732527781374738436) (lf 3293509) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319140) (lf 8412471985918548705304) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711753881) (lf 17180917879) (lf 16711753881) (lf 16711753881)) (node (lf 62129856946225) (lf 108862389141536) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14832345243) (lf 3482023) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 900812291967615016) (lf 17114341567) (lf 17114341567)) (node (lf 8265145767599913156766) (lf 936826793187688462) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2040055) (lf 8117450188125295378468) (lf 2040055) (lf 2040055))) (node (node (lf 15235080355) (lf 1116999920575774750) (lf 15235080355) (lf 15235080355)) (node (lf 7047028807) (lf 1026930673720262728) (lf 7047028807) (lf 7047028807)) (node (lf 130307497681093) (lf 8707583860102396117012) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358887615) (lf 8117459201921619902512) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 122891) (lf 3326235) (lf 8781650092559614853200) (lf 122891)) (node (lf 105015240155279) (lf 1035937878545055816) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 1112519960582537248) (lf 1744981) (lf 1744981)) (node (lf 15906726115) (lf 122056126218266) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3260753) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 9297933719155262193694) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 1044956071842349148) (lf 14967070931) (lf 14967070931)) (node (lf 70926083956785) (lf 8117459193125526880288) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 105014166282395) (lf 3441021) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 8486367060699206123566) (lf 106115691323553) (lf 106115691323553)) (node (lf 12987084341976450695248) (lf 114358739402766) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018041) (lf 882802288551657514) (lf 17249018041) (lf 17249018041))) (node (node (lf 6641602578041397330052) (lf 107213658914856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 647245) (lf 1135030259722092640) (lf 647245) (lf 647245)) (node (lf 57731273482311) (lf 999880487445282836) (lf 57731273482311) (lf 57731273482311)) (node (lf 70927023743073) (lf 8781650074967428808752) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 130855172161606) (lf 1204357)) (node (lf 3825541157) (lf 1035935128356700206) (lf 3825541157) (lf 3825541157)) (node (lf 6241755205) (lf 720654009127665678) (lf 6241755205) (lf 6241755205)) (node (lf 57731273498665) (lf 7305793440084505690132) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 401423) (lf 3178801) (lf 401423) (lf 401423)) (node (lf 62126769446953) (lf 1144031966183538774) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672326) (lf 16577331248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104127639781) (lf 7305649331493499338784) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893333) (lf 3375457) (lf 10268893333) (lf 10268893333)) (node (lf 12953526441) (lf 8486367051903113101342) (lf 12953526441) (lf 12953526441)) (node (lf 123709890977949) (lf 8559982882616152113166) (lf 123709890977949) (lf 123709890977949)) (node (lf 1859763) (lf 9445777888822361391136) (lf 1859763) (lf 1859763))) (node (node (lf 4362346527) (lf 1008913529116033048) (lf 4362346527) (lf 4362346527)) (node (lf 1728707) (lf 9150611983537613340730) (lf 1728707) (lf 1728707)) (node (lf 15101206689) (lf 8117504219226196017166) (lf 15101206689) (lf 15101206689)) (node (lf 70926889492573) (lf 990900775847247914) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 140752387571806) (lf 4630814725)) (node (lf 1044936280432255140) (lf 1135014320561684532) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16040730831) (lf 806241100255068180) (lf 16040730831) (lf 16040730831)) (node (lf 66527500509225) (lf 9445804903823055896596) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161191059) (lf 3473723) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 1135033563021803622) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 13959618640) (lf 16711868617) (lf 16711868617)) (node (lf 110621361578709332299202606) (lf 1071944679626719264) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 837756402579759250) (lf 3244397) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362592315) (lf 8412490009113151242280) (lf 4362592315) (lf 4362592315)) (node (lf 69825364418591) (lf 6493992582353198022670) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114357) (lf 8781442902787499622436) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454617) (lf 1144021518205829148) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 9371972915721065496640) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 8559982885914686996500) (lf 59930430971973) (lf 59930430971973)) (node (lf 1139548161054703836) (lf 129754184122416) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 8781650085962545086532) (lf 13355835527)) (node (lf 15906218149) (lf 1026927930309902400) (lf 15906218149) (lf 15906218149)) (node (lf 123159329751240) (lf 12013797408) (lf 123159329751240) (lf 123159329751240)) (node (lf 1117020816129196200) (lf 1071941381091835930) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 99516339658901) (lf 3227975) (lf 99516339658901) (lf 99516339658901)) (node (lf 516135) (lf 9371810764144247308312) (lf 516135) (lf 516135)) (node (lf 1117015867253129368) (lf 936856486645727300) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926084202577) (lf 127554087092256) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 9298167911833444024360) (lf 12819226783) (lf 12819226783)) (node (lf 9371950412022486253726) (lf 1071934784022069262) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2039929) (lf 9445615761434799013924) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 878296496611885096) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 9150620998433449492552) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132901) (lf 6493992585651732906004) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881521099734106302) (lf 8781541988576371720240) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1278084) (lf 3227941) (lf 8560289170271767347292) (lf 1278084)) (node (lf 131404458745999) (lf 1135017070347386952) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 882803944261713956) (lf 64327672045637) (lf 64327672045637)) (node (lf 1126030764565946594) (lf 140747824168986) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671562903) (lf 3539285) (lf 10671562903) (lf 10671562903)) (node (lf 2023591) (lf 783713204097630238) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 1153057309863182440) (lf 16846119067) (lf 16846119067)) (node (lf 111225898279994892218925104) (lf 8117504229121800667168) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 105014166282383) (lf 3408255) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197695665) (lf 1008901981559586862) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212113) (lf 129751902421006) (lf 123710025212113) (lf 123710025212113)) (node (lf 8523849851) (lf 1062946276330831914) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368103) (lf 878300894926897196) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1035953266137808996) (lf 745551) (lf 745551)) (node (lf 131407277777123) (lf 1153002877057581076) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889590881) (lf 8781713125362212110384) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 155653) (lf 70926621089889) (lf 120959433146436) (lf 155653)) (node (lf 11745435815) (lf 1116999921515298860) (lf 11745435815) (lf 11745435815)) (node (lf 99740291233317385855844362) (lf 1144039658134306916) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108608413863) (lf 8781442893991406600212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3154370575) (lf 3522857) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 1035944475614822484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804051) (lf 135801497583658) (lf 14832804051) (lf 14832804051)) (node (lf 68726792478765) (lf 8781541976481743814682) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429708439) (lf 3539287) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 8412526032412612132894) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605909) (lf 81373390077966) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023669) (lf 8191345248612301635616) (lf 2023669) (lf 2023669))) (node (node (lf 122606218076303) (lf 107215269134347) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231119008) (lf 9298023803242437673012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321377) (lf 8117450176030667472910) (lf 15101321377) (lf 15101321377)) (node (lf 16980599019) (lf 13959299114) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597575) (lf 9482770506747171569856) (lf 129756331606096) (lf 1597575)) (node (lf 128104447402149) (lf 1144021519413788718) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 12013649934) (lf 6376005711) (lf 6376005711)) (node (lf 66527500754985) (lf 8117459186528457113620) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 401441) (lf 3473717) (lf 401441) (lf 401441)) (node (lf 106114751783085) (lf 1117015865977405536) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 1112510066051481648) (lf 14430134471) (lf 14430134471)) (node (lf 1135037413930598572) (lf 8707601881097975398432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416458905) (lf 3391845) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 8412724190796216795166) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 6493974567954688507918) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121131093) (lf 882795691481841700) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830169) (lf 1135014318682636312) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 8265042170506912530496) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 8707854072781503954958) (lf 7181492323) (lf 7181492323)) (node (lf 141304224768237) (lf 1062970465587003434) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 140753327095916) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1008913531397734458) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1044933529773604884) (lf 16040845519) (lf 16040845519)) (node (lf 128108608659625) (lf 6493992588950267789338) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46731190509587) (lf 3473729) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 139646433361931) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101239449) (lf 16577691740) (lf 15101239449) (lf 15101239449)) (node (lf 1144045712696983726) (lf 7674638256163890004000) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1286173) (lf 3211631) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 8412580081105698816040) (lf 4228341791) (lf 4228341791)) (node (lf 105785658223678075989245982) (lf 8117306060842591354894) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 16443547829) (lf 122056797306916) (lf 16443547829) (lf 16443547829))) (node (node (lf 1008911880453079192) (lf 900827138461597726) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 1135012667536048192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 87970862596116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023595583) (lf 8117450194722365145136) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 335879) (lf 3490073) (lf 9445795923012080205892) (lf 335879)) (node (lf 61026184060943) (lf 1135014321366990912) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107619411) (lf 936847139521822752) (lf 6107619411) (lf 6107619411)) (node (lf 8255283307) (lf 8191147086930162090010) (lf 8255283307) (lf 8255283307))) (node (node (lf 7822122132367603810436) (lf 3244363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 1026904285441196056) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 1071964475467087940) (lf 6241869851) (lf 6241869851)) (node (lf 62129722695729) (lf 7674728328156437577760) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 52229017165847) (lf 3473785) (lf 52229017165847) (lf 52229017165847)) (node (lf 70922862469153) (lf 1035920280788975656) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329681) (lf 8117360104038119899150) (lf 70925010329681) (lf 70925010329681)) (node (lf 13872528070710259417144) (lf 8191345250811324891172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88255274378863047984037892) (lf 900827139132686376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 1026937270790029396) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041039229124) (lf 8117306064141126238228) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841401) (lf 8191345257408394657840) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286727) (lf 141304359002361) (lf 130855037943876) (lf 286727)) (node (lf 11745419399) (lf 878304193596047406) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 1144040757645934694) (lf 1794243) (lf 1794243)) (node (lf 9076843046387410583718) (lf 114359142055956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044522893318) (lf 3260715) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688745) (lf 1144030866671910996) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832803989) (lf 107764152565802) (lf 14832803989) (lf 14832803989)) (node (lf 68726792429613) (lf 8560289133987883630618) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18143619768341) (lf 3277149) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120705081) (lf 8264979101420431556638) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 8191020979543525720078) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007219) (lf 9445723845626832846880) (lf 2007219) (lf 2007219))) (node (node (lf 8191075032088930599054) (lf 878297595049787416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1597507) (lf 1026919678603984948) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 8781532962685419290638) (lf 15101305041) (lf 15101305041)) (node (lf 17114816731) (lf 15838576682) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 873787397950718084) (lf 3162371) (lf 127558113624156) (lf 873787397950718084)) (node (lf 128105521160357) (lf 954870335466537012) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731143) (lf 990890333842407438) (lf 7449731143) (lf 7449731143)) (node (lf 62129454227497) (lf 8560280123490093989908) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1225023082331373582) (lf 3408183) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 97318457409704) (lf 125357412712548) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609976631495) (lf 1153019922709741616) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856897071) (lf 10737762336) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50031738707987) (lf 3359079) (lf 50031738707987) (lf 50031738707987)) (node (lf 67623924883483) (lf 9371954882630858309662) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135028616763703452) (lf 7674566188674247294990) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389566517) (lf 96768029491236) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910173) (lf 878300893853155356) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943859833552900) (lf 9150593972437638709312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772475619) (lf 9445732842930482954254) (lf 15772475619) (lf 15772475619)) (node (lf 141304224719069) (lf 1071978764487606314) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 188423) (lf 3211535) (lf 8707755023276515573828) (lf 188423)) (node (lf 26941055131685) (lf 1116999922454822970) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 1112485875318915098) (lf 6510223439) (lf 6510223439)) (node (lf 136904835899593) (lf 8781388854094412939290) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 1144052856904466556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950537) (lf 16577822828) (lf 16711950537) (lf 16711950537)) (node (lf 62129856946281) (lf 8707655924293503942688) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51129505521685) (lf 3342703) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575611) (lf 9298023796645367906344) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612375) (lf 792711602964348942) (lf 140202699612375) (lf 140202699612375)) (node (lf 1040503) (lf 140748495257636) (lf 1040503) (lf 1040503))) (node (node (lf 2885984291) (lf 1026927928028200990) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 9372081002112122585152) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304034852) (lf 8117288049742616723476) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358985951) (lf 8781532981377116962864) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 598057) (lf 3244315) (lf 8781641079862801956934) (lf 598057)) (node (lf 91277957943850287122137102) (lf 1008916274136809483) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 1062947929088426016) (lf 14430134419) (lf 14430134419)) (node (lf 7181459499) (lf 108861986488346) (lf 7181459499) (lf 7181459499))) (node (node (lf 7822230220957885309060) (lf 3178833) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 9372080980121890029592) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 1044949474772582480) (lf 14832853203) (lf 14832853203)) (node (lf 70926084153425) (lf 8707745996286051516448) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 34636696870927) (lf 3219847) (lf 34636696870927) (lf 34636696870927)) (node (lf 11806492703664705503264) (lf 1144008871808729132) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 53332555735073) (lf 8781442890692871716878) (lf 53332555735073) (lf 53332555735073)) (node (lf 16712114361) (lf 8781650068370359042084) (lf 16712114361) (lf 16712114361))) (node (node (lf 125905692598437) (lf 1026927928699289640) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 1026943867859796064) (lf 15638012101) (lf 15638012101)) (node (lf 9003074083391570215076) (lf 9932455956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70927023808625) (lf 9445723854422925869104) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 548899) (lf 141304358969537) (lf 122059079008326) (lf 548899)) (node (lf 2751782949) (lf 963877534318641198) (lf 2751782949) (lf 2751782949)) (node (lf 5436448837) (lf 9372081032898448162936) (lf 5436448837) (lf 5436448837)) (node (lf 62129454243941) (lf 129752305074196) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113261375897743) (lf 3440943) (lf 113261375897743) (lf 113261375897743)) (node (lf 4362477613) (lf 117660831318102) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 11811577904) (lf 1761367) (lf 1761367)) (node (lf 110016824881924623630434348) (lf 6493992592248802672672) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3825475609) (lf 3277151) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 9371783745845017919518) (lf 12416622761) (lf 12416622761)) (node (lf 105181121531399715726917660) (lf 9445399576558056931342) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056403) (lf 9445732852826087604256) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140077751713934) (lf 900827138058944536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 811075) (lf 9150548933142830039098) (lf 811075) (lf 811075)) (node (lf 123709890896033) (lf 8191246159524894654478) (lf 123709890896033) (lf 123709890896033)) (node (lf 9372081034554964132026) (lf 1044942872669356074) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 565253) (lf 3293443) (lf 127558247841886) (lf 565253)) (node (lf 1044931881915957412) (lf 1035935128759353396) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449731087) (lf 1071955127135223822) (lf 7449731087) (lf 7449731087)) (node (lf 66528037642313) (lf 8707908119275567382548) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 1144039662764933220) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 16577511494) (lf 15101255881) (lf 15101255881)) (node (lf 110621361578709332567834702) (lf 999887084515049504) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 87421711769747) (lf 3309929) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 1144001175227334686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 8707583856803861233678) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980582645) (lf 8117360116132747804708) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677893785) (lf 107212853608476) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026930679425286276) (lf 1026926275673751616) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 9445795893325266255886) (lf 1876069) (lf 1876069)) (node (lf 1153060609606975724) (lf 120958090969136) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4764917767) (lf 3457297) (lf 8707800059272789360708) (lf 4764917767)) (node (lf 11879686309) (lf 954870336271843392) (lf 11879686309) (lf 11879686309)) (node (lf 7584096337) (lf 806234503990509600) (lf 7584096337) (lf 7584096337)) (node (lf 1117020816129425608) (lf 990876586591207450) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 83418980840616371656237074) (lf 3342661) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1098979476296319124) (lf 7084333434206809341976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867253227720) (lf 17181892736) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926084202601) (lf 114359947362336) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10805813397) (lf 3359091) (lf 10805813397) (lf 10805813397)) (node (lf 12819325103) (lf 9150485872852442087464) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194654) (lf 990869989521440782) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089207) (lf 8191237164420267802660) (lf 2089207) (lf 2089207))) (node (node (lf 1017911383462019235) (lf 1134993975838007326) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 57729796874309) (lf 9150611991234194735176) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497681061) (lf 8781370836397368541204) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358756543) (lf 8191246178216592326704) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 221195) (lf 3211553) (lf 8707908152260916215888) (lf 221195)) (node (lf 131404458762415) (lf 109958679560203) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 1153019921635999776) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846266603) (lf 127553684439066) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838659603) (lf 3293521) (lf 5838659603) (lf 5838659603)) (node (lf 1564823) (lf 6862972508620426952734) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 1044957171353976926) (lf 16846151899) (lf 16846151899)) (node (lf 111225898279995991999184976) (lf 8191246169420499304480) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 122606352326811) (lf 3539325) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744817) (lf 864786793483468846) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600452128) (lf 120955809267726) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16712016057) (lf 936845484885409834) (lf 16712016057) (lf 16712016057))) (node (node (lf 8412490009117514285188) (lf 1116999921246863400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745549) (lf 1144037459111051360) (lf 745549) (lf 745549)) (node (lf 61029942616135) (lf 1044916484390076436) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023743041) (lf 9445732861622180626480) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 140750776959046) (lf 1335429)) (node (lf 7046766629) (lf 107214061568046) (lf 7046766629) (lf 7046766629)) (node (lf 7315497029) (lf 806232303759261710) (lf 7315497029) (lf 7315497029)) (node (lf 66528037642343) (lf 7674728321559367811092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 663567) (lf 3211569) (lf 663567) (lf 663567)) (node (lf 7583703081) (lf 1026943873429831776) (lf 7583703081) (lf 7583703081)) (node (lf 12618104422856248672278) (lf 882803945067020336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104127590573) (lf 7674584212968361459744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780631) (lf 3490145) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 864777997390446622) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 8707556835206096961550) (lf 139103053766813) (lf 139103053766813)) (node (lf 9224480056518695862450) (lf 8781713116566119088160) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830175) (lf 1035935126880305176) (lf 6509830175) (lf 6509830175)) (node (lf 1859779) (lf 9298185936127558189114) (lf 1859779) (lf 1859779)) (node (lf 17248821409) (lf 8560226076996030562318) (lf 17248821409) (lf 17248821409)) (node (lf 68727329366109) (lf 999907975236206634) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1220741) (lf 3514795) (lf 129757942218856) (lf 1220741)) (node (lf 32438747504683) (lf 1144021519816441908) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448463) (lf 1112485874916261908) (lf 14027448463) (lf 14027448463)) (node (lf 108807456308923179341512744) (lf 720660605593452570) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 1144040762276560998) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 16577593424) (lf 14430052505) (lf 14430052505)) (node (lf 140203773485287) (lf 1153009474127347744) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 981871590655615122) (lf 3260781) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592303) (lf 7084360464600666636328) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424664186958) (lf 90169483231246) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980549861) (lf 107763145932836) (lf 16980549861) (lf 16980549861))) (node (node (lf 864779649745649816) (lf 878294296917508126) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 98530627489893313900199942) (lf 1035933474928508992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971941) (lf 8781343814799604269076) (lf 59930430971941) (lf 59930430971941)) (node (lf 1153060609204256988) (lf 130853695766576) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13355901063) (lf 3326229) (lf 8707908145663846449220) (lf 13355901063)) (node (lf 129754184655012) (lf 1035935129564659776) (lf 129754184655012) (lf 129754184655012)) (node (lf 14027440328) (lf 10738393120) (lf 14027440328) (lf 14027440328)) (node (lf 1117020815994978472) (lf 96767358402586) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117108525703317) (lf 3293511) (lf 117108525703317) (lf 117108525703317)) (node (lf 516119) (lf 8486457120597125791768) (lf 516119) (lf 516119)) (node (lf 1117015867118911640) (lf 999906881429028932) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926084202545) (lf 129753110380576) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 990879889489084564) (lf 3375481) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325167) (lf 8486529186987256873000) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (node (lf 13872528070710259515496) (lf 8117459195324550135844) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 55528357437477) (lf 878297596123529256) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614661) (lf 1117002666804641864) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474179749) (lf 90169885884436) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099733975230) (lf 8191291214212866113584) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409156) (lf 3309861) (lf 8781650099156684619868) (lf 1409156)) (node (lf 855780697969049742) (lf 1144024269602144328) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995510293) (lf 1112496871106445348) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941613) (lf 7305793443383040573466) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3359063) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 9297942726354516951070) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 5903624714399380570126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007733) (lf 8191291205416773091360) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326799) (lf 3441023) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197695649) (lf 9298185929530488422446) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490653) (lf 130851414065166) (lf 141302345490653) (lf 141302345490653)) (node (lf 8389615675) (lf 1071953475719790634) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154452519) (lf 878307491996762156) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 9150621013826612281444) (lf 876623) (lf 876623)) (node (lf 128108608643271) (lf 96766955749396) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889590849) (lf 9445795912016963928112) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 286725) (lf 70926621089857) (lf 122058944790596) (lf 286725)) (node (lf 15503532199) (lf 1135014320024813612) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 9298276031209849946212) (lf 1695939) (lf 1695939)) (node (lf 131407143526599) (lf 9445525680646158417940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5301854223) (lf 3162411) (lf 5301854223) (lf 5301854223)) (node (lf 1071961176664227982) (lf 116561319690324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 417834) (lf 14295916741) (lf 14295916741)) (node (lf 68727060930661) (lf 8560280126788628873242) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429642887) (lf 3178845) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 8486313008707584557086) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 7231790287708884205582) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056437) (lf 8560280130087163756576) (lf 2056437) (lf 2056437))) (node (node (lf 122606218043535) (lf 878287699444989976) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231053472) (lf 8265042163909842763828) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490641) (lf 8191237152325639897102) (lf 141302345490641) (lf 141302345490641)) (node (lf 16980599003) (lf 14764703786) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 1157564759124213952) (lf 130855843250256) (lf 1335443)) (node (lf 128104984289447) (lf 878304193998700596) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 882803942785318926) (lf 7449747535) (lf 7449747535)) (node (lf 57731273269289) (lf 8191246162823429537812) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 663585) (lf 3506485) (lf 663585) (lf 663585)) (node (lf 106114751783081) (lf 1135030264486920288) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038151) (lf 999897535378866224) (lf 14967038151) (lf 14967038151)) (node (lf 138554371768492) (lf 8781388857392947822624) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 828750302635278484) (lf 3457381) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9150449853405299277976) (lf 1008893185466564638) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232520916) (lf 87970459942926) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8121131061) (lf 990882084149346340) (lf 8121131061) (lf 8121131061))) (node (node (lf 6510092321) (lf 1144021517937393688) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115943860034904130) (lf 9298059838636526469184) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504023779) (lf 8781641049076476379150) (lf 15504023779) (lf 15504023779)) (node (lf 141304224768221) (lf 1071977664975962154) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 140753461313646) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 1026927929907249210) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14966972559) (lf 1071955127537877012) (lf 14966972559) (lf 14966972559)) (node (lf 136904835915977) (lf 90170288537626) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801122323) (lf 3522881) (lf 46732801122323) (lf 46732801122323)) (node (lf 64324987297813) (lf 139651063988336) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711852233) (lf 14899634270) (lf 16711852233) (lf 16711852233)) (node (lf 1076488969238724782) (lf 8117360113933724549152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143888236565) (lf 3260783) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 8486367057400671240232) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195679) (lf 8560027918612425900046) (lf 123710025195679) (lf 123710025195679)) (node (lf 16443416757) (lf 127554355527716) (lf 16443416757) (lf 16443416757))) (node (node (lf 1008911880453062808) (lf 954870333990141982) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8486466157489704943750) (lf 1144019866925006912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 7231844334202947633172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457138711704186634747966) (lf 8191237171017337569328) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 598023) (lf 3522841) (lf 8560226107782356140102) (lf 598023)) (node (lf 61026049810471) (lf 1144021520621748288) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 990890335050367008) (lf 14430150867) (lf 14430150867)) (node (lf 7315742763) (lf 8707655920994969059354) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230220957885309074) (lf 3260747) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 9298185917435860516888) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 1112519962998456388) (lf 8255168603) (lf 8255168603)) (node (lf 70926084186193) (lf 8117450185926272122912) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 52229017165839) (lf 3506553) (lf 52229017165839) (lf 52229017165839)) (node (lf 11806208975238511067168) (lf 9150620980841263448104) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332689952801) (lf 8191147080333092323342) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249018101) (lf 8707854084876131860516) (lf 17249018101) (lf 17249018101))) (node (node (lf 88255274414894044026257412) (lf 954870334661230632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638012103) (lf 1144030862041284692) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229092) (lf 8191093040436098662420) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023841393) (lf 8560280138883256778800) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 548871) (lf 141304359002337) (lf 140750642741316) (lf 548871)) (node (lf 15503581351) (lf 878307492130979886) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 1135043453861691504) (lf 1925315) (lf 1925315)) (node (lf 9076870068535266164902) (lf 120956211920916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95668115988614) (lf 3309867) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362477615) (lf 1008923977362178134) (lf 4362477615) (lf 4362477615)) (node (lf 16443416773) (lf 114361222430762) (lf 16443416773) (lf 16443416773)) (node (lf 110016824881924623630630988) (lf 8781650062872800903194) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1677910037) (lf 3293533) (lf 1677910037) (lf 1677910037)) (node (lf 8120639529) (lf 8412553054010376405022) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726983244) (lf 8559955861018387841038) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056439) (lf 8560289137286418513952) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843104918) (lf 878300893584719896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565315) (lf 1116991671688364084) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 9445615749340171108366) (lf 17248821469) (lf 17248821469)) (node (lf 17114816699) (lf 15972810794) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1089541) (lf 3195139) (lf 129757136912476) (lf 1089541)) (node (lf 128105521225897) (lf 963877534721294388) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302181903) (lf 999897533097164814) (lf 5302181903) (lf 5302181903)) (node (lf 66527500738633) (lf 8781641052375011262484) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 1117018065000661092) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798001593970114710) (lf 13154803780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826572574767) (lf 882793492458586144) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85232590831888008332066826) (lf 3408231) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957909034) (lf 1026907583976079390) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1135030266232471708) (lf 8117288046444081840142) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 7852564565) (lf 7231916400593078714404) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863954589) (lf 878307490923020316) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377215173) (lf 9298167925027583557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 8707908115977032499214) (lf 15504007331) (lf 15504007331)) (node (lf 141304224653533) (lf 107763951239216) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 319495) (lf 3293455) (lf 8781541999571487998020) (lf 319495)) (node (lf 59926672416811) (lf 1135014320964337722) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965263) (lf 12013748250) (lf 7583965263) (lf 7583965263)) (node (lf 136904835899561) (lf 792718200034115610) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 9371648634557661675544) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101141145) (lf 17180917811) (lf 15101141145) (lf 15101141145)) (node (lf 70926084202605) (lf 8781442900588476366880) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10805813403) (lf 3441009) (lf 10805813403) (lf 10805813403)) (node (lf 12953575599) (lf 8412616109902717845544) (lf 12953575599) (lf 12953575599)) (node (lf 140202699579551) (lf 9529802766) (lf 140202699579551) (lf 140202699579551)) (node (lf 974951) (lf 7305793448880598712356) (lf 974951) (lf 974951))) (node (node (lf 2886000675) (lf 1035935127282958366) (lf 2886000675) (lf 2886000675)) (node (lf 4899528773) (lf 1008916275210747976) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132963) (lf 8191075026037589147668) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985919) (lf 9445615768031868780592) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4899282969) (lf 3277083) (lf 8781650087062056714310) (lf 4899282969)) (node (lf 97318524477583) (lf 1008916280780783688) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 1112518861070893088) (lf 14698569875) (lf 14698569875)) (node (lf 8255266859) (lf 114359544709146) (lf 8255266859) (lf 8255266859))) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 6862945487022662680606) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 1062963873282097232) (lf 16846135515) (lf 16846135515)) (node (lf 70926084153393) (lf 8781532972581023940640) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 52228882915343) (lf 3391869) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268019740704) (lf 9150422825756193669166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313249) (lf 107761669537806) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249018089) (lf 9445804912619148918820) (lf 17249018089) (lf 17249018089))) (node (node (lf 125906229469349) (lf 1035935127954047016) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077641) (lf 9298185957018279116896) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041038983332) (lf 882786895388819476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70927023808609) (lf 8560289146082511536176) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358772929) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1008913530592428078) (lf 3288670245) (lf 3288670245)) (node (lf 6241787981) (lf 806225706689396750) (lf 6241787981) (lf 6241787981)) (node (lf 66527500755045) (lf 130851816718356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837191354310790) (lf 3457327) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7583703085) (lf 1117010368419266646) (lf 7583703085) (lf 7583703085)) (node (lf 52232641470535) (lf 12013928496) (lf 52232641470535) (lf 52232641470535)) (node (lf 110016824868412175078228012) (lf 90170691190816) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 8265006123018195828766) (lf 12416622745) (lf 12416622745)) (node (lf 105181121517887267174711324) (lf 6493947546356924235790) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056371) (lf 8707908125872637149216) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 954870333587488792) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 1008908578629353530) (lf 1614019) (lf 1614019)) (node (lf 141302345474209) (lf 8707754993589701623822) (lf 141302345474209) (lf 141302345474209)) (node (lf 2072701) (lf 1071964470836232234) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 129757271130206) (lf 2483200005)) (node (lf 1044936279962468516) (lf 107214464221236) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027448519) (lf 1153019920428040206) (lf 14027448519) (lf 14027448519)) (node (lf 66528037642281) (lf 8781695095570539806740) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 126456924340326) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 13959299123) (lf 16711950551) (lf 16711950551)) (node (lf 110620845065368920025317422) (lf 1044923081459843104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 102815008792731) (lf 3178861) (lf 102815008792731) (lf 102815008792731)) (node (lf 137451504287898) (lf 9372080983420424912926) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332690001951) (lf 8781370833098833657870) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114405) (lf 8191147092427720228900) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863938201) (lf 1116999920441557020) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026937276495052932) (lf 9150611986836148224064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139264581) (lf 693635709294297108) (lf 57731139264581) (lf 57731139264581)) (node (lf 1153060609606975708) (lf 122057602613296) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10134610055) (lf 3178773) (lf 8781587035567761784900) (lf 10134610055)) (node (lf 130304007577765) (lf 963877535526600768) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298487368) (lf 98417028448288) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1117020816129425576) (lf 999883785980166170) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980840616371656237060) (lf 3162439) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098977826827436180) (lf 9150395792063801491480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867253227672) (lf 891820490371940420) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 62129856913489) (lf 120957017227296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506840682645) (lf 3391859) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325087) (lf 8265096200508301541416) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161129118) (lf 1044913185855193102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2023655) (lf 8707745998485074772004) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 1135014319085289502) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 9298185943824139583560) (lf 5436416069) (lf 5436416069)) (node (lf 134706081112293) (lf 9445453623052120358932) (lf 134706081112293) (lf 134706081112293)) (node (lf 140204578824415) (lf 8560181059691454447664) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 352267) (lf 3277089) (lf 8781695128555888640080) (lf 352267)) (node (lf 131403519221903) (lf 109964249923656) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995624981) (lf 12013830180) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040943843) (lf 129752707727386) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838725143) (lf 3375445) (lf 5838725143) (lf 5838725143)) (node (lf 2023615) (lf 7084333437505344225310) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 1071984266676387944) (lf 14967070875) (lf 14967070875)) (node (lf 111225898279995991999184944) (lf 8560181050895361425440) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 88521357582479) (lf 3359103) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744801) (lf 9150449847353957941294) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976450596896) (lf 122055320911886) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445854497302812360888) (lf 990888681219162154) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8412526037914533249156) (lf 1135014319756378152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876621) (lf 9298276029010826690656) (lf 876621) (lf 876621)) (node (lf 57731273252903) (lf 1062930883167993876) (lf 57731273252903) (lf 57731273252903)) (node (lf 70927023611969) (lf 8707908134668730171440) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597573) (lf 141303956119745) (lf 120960238452816) (lf 1597573)) (node (lf 7046832169) (lf 1116999921649516590) (lf 7046832169) (lf 7046832169)) (node (lf 7315628109) (lf 720654013691068430) (lf 7315628109) (lf 7315628109)) (node (lf 62129454243913) (lf 8560172037099036901396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288604687) (lf 3375413) (lf 3288604687) (lf 3288604687)) (node (lf 7583834161) (lf 1035951072684589152) (lf 7583834161) (lf 7583834161)) (node (lf 12618104419007622332438) (lf 1112496871911751728) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 138554371817700) (lf 8117306070738196004896) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711688377) (lf 9150449838557864919070) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 9445426598155821203470) (lf 139103322218709) (lf 139103322218709)) (node (lf 2007157) (lf 9445804910420125663264) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293663) (lf 83570400452632) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 1116994970223247418) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 8707800029585975410702) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020102025499227619436) (lf 1044943972181000234) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1351813) (lf 3547567) (lf 130857453863016) (lf 1351813)) (node (lf 58827831861283) (lf 878307492936286266) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 12013699092) (lf 14966972615) (lf 14966972615)) (node (lf 108807751488355205353373736) (lf 87971265249306) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 136352529055856) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 14764703795) (lf 16711868569) (lf 16711868569)) (node (lf 131407411994799) (lf 96767761055776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 981886983952629915) (lf 3309933) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592287) (lf 8264952085320225423400) (lf 4362592287) (lf 4362592287)) (node (lf 105784551419033653416149022) (lf 7231862345302922264590) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980549845) (lf 108862657576996) (lf 16980549845) (lf 16980549845))) (node (node (lf 1008894837821505688) (lf 878297595452440606) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98531217785703672605851654) (lf 9150620994035402981440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328477483045) (lf 6051252713483388846100) (lf 64328477483045) (lf 64328477483045)) (node (lf 2089087) (lf 140749300564016) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3227927) (lf 8781695121958818873412) (lf 13356032135)) (node (lf 1433647) (lf 107215269527616) (lf 1433647) (lf 1433647)) (node (lf 15034097870) (lf 16577200160) (lf 15034097870) (lf 15034097870)) (node (lf 1925227) (lf 7231916395095520575514) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 3342663) (lf 99516071190661) (lf 99516071190661)) (node (lf 319511) (lf 954846691403137048) (lf 319511) (lf 319511)) (node (lf 1794139) (lf 1044942877702815812) (lf 1794139) (lf 1794139)) (node (lf 62129856716849) (lf 130852622024736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1026913081534218280) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051153) (lf 7231916388498450808846) (lf 53332690051153) (lf 53332690051153)) (node (lf 113643749955258445950943288) (lf 8781541981979301953572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 55528894308389) (lf 878300894658461736) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 1144024264971518024) (lf 13490512069) (lf 13490512069)) (node (lf 134706081079493) (lf 7231862348601457147924) (lf 134706081079493) (lf 134706081079493)) (node (lf 9445881518900173848766) (lf 8560226095687728234544) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1409180) (lf 3326245) (lf 8781695135152958406748) (lf 1409180)) (node (lf 1071961176731410598) (lf 963886881576763476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327135043605) (lf 891811143516471332) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727060930667) (lf 8560172040397571784730) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671546515) (lf 3408215) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 9371729702649489375262) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 6051198666989325418510) (lf 1810525) (lf 1810525)) (node (lf 958563) (lf 8560226086891635212320) (lf 958563) (lf 958563))) (node (node (lf 122608365609119) (lf 3473791) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197630113) (lf 1135002771931398190) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 140747018862606) (lf 123710025212065) (lf 123710025212065)) (node (lf 8523833403) (lf 1153018270220419114) (lf 8523833403) (lf 8523833403))) (node (node (lf 6912548903) (lf 900827139401121836) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 9298194966416557129828) (lf 647179) (lf 647179)) (node (lf 128108608643239) (lf 8117360107336654782484) (lf 128108608643239) (lf 128108608643239)) (node (lf 70926889525345) (lf 9445804919216218685488) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 548869) (lf 70926620958785) (lf 127556503011396) (lf 548869)) (node (lf 11745419427) (lf 1144021519279570988) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 9372081021903331885156) (lf 1794255) (lf 1794255)) (node (lf 9076870068535266394310) (lf 107762072190996) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5301985295) (lf 3195179) (lf 5301985295) (lf 5301985295)) (node (lf 1450033) (lf 1117009268907638868) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 1466410) (lf 14832804037) (lf 14832804037)) (node (lf 62129722662957) (lf 8781641055673546145818) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7895918115861830975622) (lf 3195229) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 810734801861902366) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767885) (lf 7305577264003856629774) (lf 53332555767885) (lf 53332555767885)) (node (lf 2007267) (lf 8707854082677108604960) (lf 2007267) (lf 2007267))) (node (node (lf 122608365592719) (lf 878288798956634136) (lf 122608365592719) (lf 122608365592719)) (node (lf 9445602264933327044768) (lf 1008905280094470196) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025113761) (lf 8560172033800502018062) (lf 123710025113761) (lf 123710025113761)) (node (lf 16980598971) (lf 14898937898) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 1157564758855778496) (lf 140751448047696) (lf 1597587)) (node (lf 101716705222821) (lf 878307492533633076) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465167) (lf 891811142040076302) (lf 5436465167) (lf 5436465167)) (node (lf 66528037642341) (lf 8781541973183208931348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 663601) (lf 3522869) (lf 663601) (lf 663601)) (node (lf 106114751766697) (lf 1144037463741677664) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038103) (lf 1112511165563125808) (lf 14967038103) (lf 14967038103)) (node (lf 1957999) (lf 9445471644047699640352) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3506533) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150593953745941037086) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 7231844330904412749838) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389566565) (lf 999889283538305060) (lf 8389566565) (lf 8389566565))) (node (node (lf 87046201075363972919820312) (lf 878288799225069596) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 97926090784102505085681668) (lf 8412724209487914467392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 8560289127390813863950) (lf 15772459235) (lf 15772459235)) (node (lf 139105067180253) (lf 1153042459476590634) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1105927) (lf 3326217) (lf 7674737355146901635140) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1035935129162006586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714383) (lf 806232304564568090) (lf 16040714383) (lf 16040714383)) (node (lf 136904835915945) (lf 7231862351899992031258) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741530148) (lf 1135043458626453624) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14295834777) (lf 16577708126) (lf 14295834777) (lf 14295834777)) (node (lf 1144045712696787118) (lf 8191147090228696973344) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51129505521691) (lf 3285391) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341871) (lf 864783494948585512) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 8707601871202370748430) (lf 140202833862871) (lf 140202833862871)) (node (lf 9298276040562678857908) (lf 129753378816036) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1335331) (lf 1008893184392585246) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 9298276011418640646208) (lf 1646665) (lf 1646665)) (node (lf 107598382910851810972958756) (lf 7305631310497920057364) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 115457138711704186634616894) (lf 8560172052492199690288) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 335897) (lf 3162395) (lf 8191345269503022563398) (lf 335897)) (node (lf 61027123585067) (lf 954873085252239432) (lf 61027123585067) (lf 61027123585067)) (node (lf 14295916691) (lf 999897534305124384) (lf 14295916691) (lf 14295916691)) (node (lf 8255299691) (lf 8781442897289941483546) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230218758660702340) (lf 3293515) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1134990677303492632) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 1153029268759904324) (lf 6376087579) (lf 6376087579)) (node (lf 70926084186161) (lf 8191237162221244547104) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 17044242358287) (lf 3539321) (lf 17044242358287) (lf 17044242358287)) (node (lf 11806492703664705568816) (lf 1116985074618597416) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010329633) (lf 8560081961807954444302) (lf 70925010329633) (lf 70925010329633)) (node (lf 16712114409) (lf 8781641061171104284708) (lf 16712114409) (lf 16712114409))) (node (node (lf 125905692565667) (lf 963877533915988008) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 9298185951520720978006) (lf 14027399365) (lf 14027399365)) (node (lf 8707908163813707907236) (lf 8781388850795878055956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023841377) (lf 8707854091473201627184) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 286739) (lf 141304359002305) (lf 114362497499206) (lf 286739)) (node (lf 8486285992611741450374) (lf 900827139535339566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 1144050653250650224) (lf 1925339) (lf 1925339)) (node (lf 9076870067985174806694) (lf 122055723565076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113260302033030) (lf 3326251) (lf 113260302033030) (lf 113260302033030)) (node (lf 62126769446959) (lf 1026938375871692886) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 135804450734122) (lf 14295802005) (lf 14295802005)) (node (lf 110016824881924623630630956) (lf 9445732849527552720922) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2214797333) (lf 3162463) (lf 2214797333) (lf 2214797333)) (node (lf 8120639513) (lf 837756399626174494) (lf 8120639513) (lf 8120639513)) (node (lf 105180088500219139439820828) (lf 8707529813608332689422) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023651) (lf 8707863089876363362336) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104910) (lf 878304192119652376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 581699) (lf 1144013269855240244) (lf 581699) (lf 581699)) (node (lf 15101304993) (lf 7674737325460087685134) (lf 15101304993) (lf 15101304993)) (node (lf 16846250171) (lf 17180917802) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 172037) (lf 3227907) (lf 130856648556636) (lf 172037)) (node (lf 828759099802173604) (lf 1008913530995081268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449862223) (lf 1044933529370951694) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738601) (lf 8560289130689348747284) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3506487) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961000) (lf 1135032463510175844) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101255893) (lf 16577495108) (lf 15101255893) (lf 15101255893)) (node (lf 61030076833839) (lf 891800691847544864) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590957989897477251082) (lf 3424615) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104751532957909018) (lf 9298185920734395400222) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 8191075022739054264334) (lf 1826911) (lf 1826911)) (node (lf 7852564533) (lf 7305703376888051138596) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677910169) (lf 1008913529384468508) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276696404162) (lf 9371954901322555981888) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772442787) (lf 9445777878926756741134) (lf 15772442787) (lf 15772442787)) (node (lf 139104664527069) (lf 108863462883376) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 581639) (lf 3326223) (lf 9445624786226239815748) (lf 581639)) (node (lf 59926403964965) (lf 1144021520219095098) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223433) (lf 16577151002) (lf 6510223433) (lf 6510223433)) (node (lf 128108474212521) (lf 10335109146) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83417800140907063963435012) (lf 3260741) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 8412426949922274918424) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950489) (lf 17181335680) (lf 16711950489) (lf 16711950489)) (node (lf 62129856946257) (lf 107762877497376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537361557) (lf 3457393) (lf 10537361557) (lf 10537361557)) (node (lf 12953575583) (lf 8486403086197690269736) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194702) (lf 882783596853936142) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 974935) (lf 7674728330355460833316) (lf 974935) (lf 974935))) (node (node (lf 11208532131) (lf 107212987826206) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 9371954905720602493000) (lf 5436416071) (lf 5436416071)) (node (lf 128108474425541) (lf 8560009907512451268628) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358887647) (lf 7674737344151785357360) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740205152083657146372) (lf 3293467) (lf 8781641085360360095824) (lf 9740205152083657146372)) (node (lf 131403519221927) (lf 1026930679290298440) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 1071955128343183392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040960235) (lf 120956614574106) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3244369) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 7084306415907579953182) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 1112519963803762768) (lf 14832853147) (lf 14832853147)) (node (lf 62129454063665) (lf 9445615759235775758368) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521357615247) (lf 3416479) (lf 88521357615247) (lf 88521357615247)) (node (lf 11806492703664302850080) (lf 8412580084404233699374) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 70925010214945) (lf 108861181181966) (lf 70925010214945) (lf 70925010214945)) (node (lf 141303956185273) (lf 11811553322) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125906229502117) (lf 92366493474856) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 1117015860944175200) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892455) (lf 990873288056324116) (lf 1892455) (lf 1892455)) (node (lf 70927023808577) (lf 8707863098672456384560) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1106053) (lf 141304224751841) (lf 129755660517446) (lf 1106053)) (node (lf 57727649128485) (lf 1026927929101942830) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315529805) (lf 806229005224329230) (lf 7315529805) (lf 7315529805)) (node (lf 57731273498697) (lf 140747421515796) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 270351) (lf 3522863) (lf 270351) (lf 270351)) (node (lf 4362477609) (lf 1135024766928781398) (lf 4362477609) (lf 4362477609)) (node (lf 52232641372183) (lf 11812134960) (lf 52232641372183) (lf 52232641372183)) (node (lf 110016824881924623227781164) (lf 7231862355198526914592) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 8412580075608140677150) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715324264476) (lf 84671925010446) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1859795) (lf 8781695102167609573408) (lf 1859795) (lf 1859795))) (node (node (lf 2214846489) (lf 963877532842246168) (lf 2214846489) (lf 2214846489)) (node (lf 1630403) (lf 9150593969139103825978) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 9445624756539425865742) (lf 17248821457) (lf 17248821457)) (node (lf 68727732019293) (lf 1153029265336860714) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 130856782774366) (lf 4630683653)) (node (lf 1044936280432255142) (lf 1116999922052169780) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14966989007) (lf 806232304161914900) (lf 14966989007) (lf 14966989007)) (node (lf 62129453998121) (lf 8781713109969049321492) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 417827) (lf 1117019164512288870) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 13960110160) (lf 15101255833) (lf 15101255833)) (node (lf 110621361578709332567638062) (lf 1062937480237760544) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 120407194837147) (lf 3195245) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 6420241649148895789096) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 9445453619753585475598) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712114389) (lf 8707655926492527198244) (lf 16712114389) (lf 16712114389))) (node (node (lf 123708011454621) (lf 1135014318951071772) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 9298185939426093072448) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 6493947549655459119124) (lf 59930162520133) (lf 59930162520133)) (node (lf 1153060609606910172) (lf 127555160834096) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 11208351879) (lf 3227925) (lf 8191345268403510935620) (lf 11208351879)) (node (lf 15906250925) (lf 1008913531800387648) (lf 15906250925) (lf 15906250925)) (node (lf 123159329751240) (lf 10737836064) (lf 123159329751240) (lf 123159329751240)) (node (lf 1049465172316979368) (lf 1062934181702877210) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (node (lf 516153) (lf 864774698855563288) (lf 516153) (lf 516153)) (node (lf 1117010369560772760) (lf 1112497972765573188) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 62129856913457) (lf 122056528871456) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832378013) (lf 3424627) (lf 14832378013) (lf 14832378013)) (node (lf 17114325179) (lf 8412670153098246389800) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918370892693662) (lf 1062927584633110542) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2023639) (lf 8781532974780047196196) (lf 2023639) (lf 2023639))) (node (node (lf 29139809902627) (lf 1144021518340046878) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047028805) (lf 1035937872975020104) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132933) (lf 738671705568083988) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099734106334) (lf 8707755012281399296048) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11544002692) (lf 3178789) (lf 8781713142954398154832) (lf 11544002692)) (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 16577232932) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846282987) (lf 130852219371546) (lf 16846282987) (lf 16846282987))) (node (node (lf 84023517438318590189256710) (lf 3490133) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1368215) (lf 8486285987109820284958) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 1153049059969204328) (lf 14698569883) (lf 14698569883)) (node (lf 111225898279995991730552880) (lf 9445624766435030515744) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 122606352326807) (lf 3383707) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115288670369) (lf 9371846805035894243374) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321437) (lf 127552879132686) (lf 15101321437) (lf 15101321437)) (node (lf 2056315) (lf 999895880608120874) (lf 2056315) (lf 2056315))) (node (node (lf 8412526040113556504708) (lf 1144021519011135528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647235) (lf 9372063005305799114848) (lf 647235) (lf 647235)) (node (lf 108203214782563847118798886) (lf 1071938082556952596) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889590897) (lf 8781695110963702595632) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1204359) (lf 1157564759124410592) (lf 122059750096976) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 1135002771931029550) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695823) (lf 1112477078420455438) (lf 1695823) (lf 1695823)) (node (lf 62129454243881) (lf 8707745989688981749780) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5436088335) (lf 3391797) (lf 5436088335) (lf 5436088335)) (node (lf 91882494649641645491191848) (lf 123152819290179) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12618104422856248573974) (lf 891811144321777712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 130307833233580) (lf 8191093047033168429088) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10805780629) (lf 3539297) (lf 10805780629) (lf 10805780629)) (node (lf 12416524441) (lf 9298023791147809767454) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 6051252710184853962766) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389599349) (lf 792723697592254500) (lf 8389599349) (lf 8389599349))) (node (node (lf 4362346525) (lf 107212585173016) (lf 4362346525) (lf 4362346525)) (node (lf 46734412161093) (lf 1144016568390123578) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 8781587005880947834894) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 14020102025499227553884) (lf 999920069864292394) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1613957) (lf 3383707) (lf 140753058660456) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 900827140340645946) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 16577101844) (lf 16040714439) (lf 16040714439)) (node (lf 136904835916005) (lf 8560009910810986151962) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7748434236364146507923) (lf 3408193) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 138546787516483) (lf 1466515) (lf 1466515)) (node (lf 15101239497) (lf 14765416540) (lf 15101239497) (lf 15101239497)) (node (lf 140203773452463) (lf 7231916398394055458848) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981886983818403986) (lf 3342701) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523358271) (lf 8412526037910170271784) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664121374) (lf 7305649321597894688782) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980549813) (lf 114360215797796) (lf 16980549813) (lf 16980549813))) (node (node (lf 8265006124671624773784) (lf 878300893987373086) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486466157489772093634) (lf 9298194946625347829824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139018789) (lf 720657307058569236) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023824991) (lf 7305793455477668479024) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 891803995751956615) (lf 3408153) (lf 9445777908613570691140) (lf 891803995751956615)) (node (lf 26941189349391) (lf 1116999922857476160) (lf 26941189349391) (lf 26941189349391)) (node (lf 15034097864) (lf 882803943993278496) (lf 15034097864) (lf 15034097864)) (node (lf 7449976939) (lf 7674638252865355120666) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 9371900836136794882072) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 1112516664463523908) (lf 6376104027) (lf 6376104027)) (node (lf 70926084186217) (lf 140748226822176) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18144022454287) (lf 3424633) (lf 18144022454287) (lf 18144022454287)) (node (lf 1581121) (lf 9150611973642008690728) (lf 1581121) (lf 1581121)) (node (lf 70925010329693) (lf 7305703364793423233038) (lf 70925010329693) (lf 70925010329693)) (node (lf 13872528070710259515448) (lf 8117504231320823922724) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 55528894341157) (lf 878304193193394216) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 8412724220483030745172) (lf 128106595147973) (lf 128106595147973)) (node (lf 134706081079461) (lf 7305649324896429572116) (lf 134706081079461) (lf 134706081079461)) (node (lf 9408965512754617893054) (lf 8707800048277673082928) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11544002692) (lf 3375401) (lf 9445777921807710224476) (lf 11544002692)) (node (lf 1071953480082833550) (lf 1008922871206674443) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509879364) (lf 1071955128611618852) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68726792478821) (lf 8781532969282489057306) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642899) (lf 3424599) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 6862999530218191224862) (lf 4362543157) (lf 4362543157)) (node (lf 53332555817045) (lf 666610812995141646) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007667) (lf 8707800039481580060704) (lf 1007667) (lf 1007667))) (node (node (lf 87421577519247) (lf 3506559) (lf 87421577519247) (lf 87421577519247)) (node (lf 869299194036617376) (lf 9150422829054728552500) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321425) (lf 7305793436785970806798) (lf 15101321425) (lf 15101321425)) (node (lf 8255266875) (lf 13153894442) (lf 8255266875) (lf 8255266875))) (node (node (lf 6912532515) (lf 1026927928967725100) (lf 6912532515) (lf 6912532515)) (node (lf 876611) (lf 1117018059967430756) (lf 876611) (lf 876611)) (node (lf 131407277777095) (lf 8191147083631627206676) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889525313) (lf 108864805060676) (lf 70926889525313) (lf 70926889525313)))))))
set_option maxRecDepth 524288 in
private def p34493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ec8bf8093011e154c2799190a39324dc4b588eca38f403c1439199238b02a476851c385e60dfa42bc95910ad219e43391c192d2232247fc96111fd46fe3b6881ea2af13a48ab51b38822461633b86750e3545fe0bd917492e71094211906c927b0a1c20f83fb07f20fc405389731ade405c8078431202646fc768858721da11647049199202246cc8bf8515121a245449e9184a2ff43b47048143029201e4735801902e645fa8d9c47b236546fe4b9809d1add46168c28692a333055c8cc51bd8b2611628ddc4f5027945d62c49174a3731c1c38887b8a36f1ccc3dc51b58f0e0cc28c3c39b0e3525ce1439187014e403c8d890ed1c12405c1fd83f112e643b4704841f07f60fe41f8918d011e404400b807b04921a4c49d89471216144c28a855b08f611648d9c3e71ffd46c60518ed0a35f050c1439198a35b053403c51ab8246070a8d4c31b06fd469e2af8512a34b0c641c051a386b609f28d0c2cd01cd467e8b781c2a33b431c49a5187828646624b9c15d02de39ac4b9918710e21a4c45d893e92e70ff41fc8972a337167422e519980f201f401e825aa32f023c00b8078a32b161422e5193890e149a43ac94710e9241e4b58906a323015c02a827922de463e3ab81c3097a048c41182fb0e161ee28c6d17b2317005c0475189927642fc289457b89d21f3c2bd8554a30f405c8c2c24d1f011f562be815709d2155429385290faa460e39e87b2a3030e5401f85db076545fe27a813aa2fb406c3e79018a2f7055c03c51798eae1d4c2a74933806616fc10d8933075145de13a80908ed31da438d486d928e21b28bac7cf0aa945ce3b68828a2e3155c486516f86ea0dec17d516d857e0af4015516b8bfe0f7c1e151698eca1c6a8b3c17502f20bea8b2c1fd2105155e48a893c8aa7155c2038552a2c710242078550a21f1d4c1ab910e8fb71d4c3ed51618f0e1eca8afc321046d45763bc874b0fca1ab43e2515b8572036418a82d2a2b3163c294419385ce0b8c0c951578afa14a2474c8e90805455646588ec92eb0d441c0484592b2211241cc83912e9454e4b58936865f22fc1644129856a04a41975151856a0cba8a7c2e705c606228a6c8bd229725dc4ba51498ea20c843ba514789ce05b40965145836e0e124b9c0b10259232e4b588ca918b2314463897291432584450514381960b22459c97711654506102860aa2730d3489c513f87060bcc092513d8b9a1c6a89dc18f059144363a88321221944e610182a504f544de3a8864d0ee944d63a8910c8907120c38d51198e920c1488c5133823e0382898c20305091c4e38987b4a25f0d6c36248fb85e208ba453c7490e4642643b0883911f520f641e88a685930acc164512d8ea61e043eb512b85720c4439f82d2907325dc4ad432d907222d4196488192a22202894c8c112bf25844af51278e761ed2892c0831125448e41d896485ab0ae416a51218f021eca88fc88112a2258a88ec2b906220b4a88dc30d0e920acc39281d922331d84163818f913e25720c5c18b05e6063a88bc83d118921864b08860a22b030408a51138ea21cd488882e50ee9254e3a88739062e1dd241fc83f12a61c0242fc89f10bd44462d2860a917f22fc44fc96f113d443e3c687da915320fc45482de925725dc495510d8e661dd24a7c951129d442e3c0871aa2131d4c1ad87db0fba1c5413782faa20f1e043da5105820e0bea431c3ed08b520ee41d8862a2070aec3a9878d0e350b4615c82d0865b0ad4196510192ee23ea140c7810fb109fe13f82f1050143fe4678859928e21623ddc4ef02750b3e15c82ce8f6f1eec38287b6866b0aec3c3833496770c2c1828b3aa1fb1cec3dc87110bc917b639e87b88bcf1d5410485ad0c110e262f387070bd90e161c482e3070943ee5d78bf3100a2fda87cc2e305e208d2606cbc1181a1fa460750f782ae43d601f8078a1e71d042f150f1902a0d443ed50ef863e08da876c15321d143ae06d90e9807601e2873c37906e60bea872c4a5078124ce468863b106b20d449950e384b2438601e807aa1bf24e486ec9591199436e1788380893f1d3c24f50d98076056403c50d7807e0eca449c26b05be224c4b088ac87870e5c1e150d5807e01ea869c33b068e2b62868c319063e070a867c25300f522564a8889484730814306423384660b9411c50cd841a169430450cb8dc6430a864c0750481431e4b48884a18b0e3420d85b900660ea2861c41b0b721a42860c311070542fe4a3890aa17b0e342e083a8a1770e3420d85c100720ea285cc73b0e35223641a888ca16f00e41c683a903ca42d6468887b922a21ea859c4f10e3542c621c843b050942be1ac82faa15b19bc34f488792d6221a84ed09d110d42ae21d845aa15313d420850a78cd2098412050a58072085c2df81e291fb1c0447e896f12a923564b488d4a1470b7c44e89771151428621c845aa12f0d743c09096909325a4424509f92d2219a84ec96b109521e64ac8878a13710ec048491b923a246a84cc4610935425e3a98549101a1f6a84ac755040a0bea849c4470129067619e819d06d942463a986bf211f08343074c09a11a30243158b64a11b184c30c8b6681f712b407d84da8b8b184c2d085c4a1170bfc15981df058d4226116822505f5421e02d83c4a10b0bfc1b350838b4217da3adc7490eb52b5617f830915a9) (ReplayFast.packedGroup 6 0x480e3e78824a2eb156c8ba85128a0b141434951fb808247ea900c9150d6947fe84f84e3025a004445551fd89c604c60588130a3cf17cc1de51b5922a236a8bac7990b36409a05bc0b7027545ae2498552a11b42341d35165822e07128a3c5ff0d89047613a8092822f045c08e82faa23309d42238092a1cb0df40e050a78882016404a46018c02083a84cc3ab074e16e4846c3c7204242162ff83c2a107110402c808e92ef08a41584973883e024c047827500b24094215900e92670f5c49940fb8eae03ea4b7c725223125b621c919a92d7110c8ba496980e6451a4b0c74d22c9256621e90e4847f01d411f424580ea09124abc74d210517de3a685f6874f0e341d3424780ea091a121c0750485255603a90a687570e341d543a5871a0e921d4c38d075112663a7849889371d3c24d49518e9e42623afc7490ebd1d8e3a487628ebb1d243ae47618e921d8224ec74f09391f1e3a587c68f8b1d2c3e2413180e604c2097c073025d0ef61c783bc92831854846412d80e604b2163c2b3058d0b2e15982ca811701c404543bb871e0eea492c3392109247615d91b49217111448548c7884225ca45dc43f22d5225e46388969107231c4414865918e2192380c9610e0121764b0885c906f22ec41b488f9176223a43ec8bb10f921c645d887090b722ec42d484f9176213a457c96b115d20b64b5882c9203247448048f7923a23da491c9511249214e4a88852921f25bc4aa48e792de25b2472c96f124522d64b788b4912325dc44840f792b203da417c959105d23664ac88d8915725a4455482b92d220aa471c969128123864b4890e8e03255c380440391ca100a46fc8e3080522be4708402915b239c20148ab91be100a16fc8af05bd217645682de906322ac16f40f790ba03da00ac831002920b64168014906f20dc00a483390660052417c82f002920ae4158014a39b0e341eb85b90066457620d91cca2830d1c8ae51378eaa4502140c7530501444e1909136a22318fc88950f18eaa444286bc75321e12cee1868b3aa19b1d5486642398eaa08e2862c3d721890f161cb83c4877f0e5c1df5087872e421a3ebc7530fad2b561858ad48fbf1d4c3ef47d98ea61f62237c39908dd1dd63a887748fbb1d4c3ee40bf857e02fa169c2b905a5182e3aa860aa11f1d54847460f8eaa183a303c7550c0d422e397908a8c131d54304460d8eaa18321e0c397078116c61cd85b0875f0e541d743b5872a0ed21d9c3950765074e15e81d2895b1d5c2564947888e479a4a2c39521ad2336811815721ee45ec03e9001005a00f4124838d08363cfc7c185c100ea19943488935127225a44ac858f11be233420183ab09ba11c429349138d6e14fc4a28947122547ee17d811d059a03828c9c58f232547e621f8410a3c713b48f151f7880e149a8fac58f23e705bc3dd81c1003e02ec1b88377011a252613682fa922b24544a451f1872a121c1da51ef8f821ada0ebc06f03ae033a8f6c2750d8947ae32f86b6a39b0ea48bfd0df0d21211e45d88468af7164422e42418482107c8f58cb7201e408c214842b0dce407c8129027239a05ec2bd917ea39b47348f5c24108421ba480b51e984560bea8f3c05704ee02428f2c73b0f71478e275871aa39f13cc8d751b782f646328d8d1710d2922c616f88c7116146be41291b7104d21a64b58868a3130c641bf493d8cb619642d2860e87630e541d84241a35e0902485c4f5030646c2120c241127a10a420f83fb07f20fc48c4903523c6479c81491e521da466c70790390f321a4c49d894712161454289847b0ab6473c80251e788520a1c8cc91e581463b5a8f1c24904a243847a151898482107c8e19188a3c332fc66182faa32b07ac11951898482478c20f919523c246241248251049a43847905189883e11742ad80a307f60fe41f89188a3c7090420f85798af211728f0c0a31db547761cc8410a3133b548ee9188808b0e5402283b2a3bf400c3cc900ca3bb3b7c3cc8ed4a3b7295c53287ed14bd47664858947119d46c68d8813aa3a71e2c3ed51cf87ce11628e0c3ed08bd22168e08884a387161c22e518f863624de8e1812486670aec1aa8332913715b428945db85760cca198c2bb0661090649e842b085a10a42108287083e473c65b8d71203e40940bd824102864664049917f04f2463a120c93d0842107c8e7842d1ae210a480f817b085640948118cbb196e0a1c1fe83fb07f20fc48cc808f0126407400b802100ae015412e827905f63e0c126917f204e1e643498935126e24ec4b4896b128e221444d890b0482144c28a81cb0ab63cfc86891d302a6048c70581c308f60d7c1889001053e07d410e85db204145fe0bd858922fd475e0a9811f03791f562bd87d4a3ab050c03c518f8b06474a8bfc08f00aa015c3e7917f0aa61d5c8b7517f812609e4047805500ae16243e7917f0aa613cc8c7492f92c224ba8e9c1c1037a0c6c1c051cfa39e24f28e8c7cf204d46268c48692a39f10848e6c0a31da525564aa8700a39700840f951c7828246c600f808ea2fb028c780493d883e24f480b917d2362471c80887992336406a8e3d1b1050e46628e2c023082145f680b893d201e108c80991c720221e6480d917d0b1247128c8c50f120e23b28bed00f084a108c8099017127a471c808879922fa406c2138d6f203232c4659841f238a)) (q (ReplayFast.packedGroup 6 0x48c446f90dd006602647d89023083a43b403e89771c154396124824f21c948c60a1814d02a639b470580b10259003627184df1cda05cc80f4007807e408c3329159083a01c4005815d21da43d486a8e0b028605340d582491cda138c05891ff025a21dc43684030026001c1c7800d213a403c12e825f1f62433c79f916b03c608441575159a03a3e0c91782492046199487b90010066106c1c6804902ae01c400590d900f2006401e8f3f0b82072c8ac88e9115621f446481e300d60ea28acce0b1f061994800841b071a13749188e6d02e204fc48e9158a463139c058901f106e455c49f87950d294276045909d219148be0ab807ca45700ec03b521f8e821242341c7410bd51a0623d8037083a1a0c340851523b2482290dc867241146ae0e590c88017002c7c149c78bfe0efa3eac8c909c622aa005d0230cca01d4005838d0faa1074019885b138e006401d803d1c163cfc2e09209119222ac26e84e3027639b24e3c7d520461074005866500f2216e0198075071a050c0a681531cda382c27180b108f623a4455885b1192034403483a68017408c3ea841d001632dc65d9001007e271c6b884472232251c841808f01263ec403c90d5201e015413c8143029a09241c782fb1f0639b403a866509c622ac49a8905143e45d4813916f2355271e80089c72433050c87a51cf8bfe40828b5c5b30b7625141ef9020938f40044e390f4a15314d42874abf888642a2530c7410bc9287e20e87990dce1a4a4e3c9c7240d274e25283be938f054c705802f0092053473680b10faa138c038803f2046107400590cf21aa3cfc1248f830cca14140e5838f201e274c80f816d12d247fc4378877120a22348ba90c9138e09742af902724160f7410883b30b66078a4e9d0231f061994124841d09fa483446690270f6e274c04190c9143e222c15190bf14c22afc4048512919b25ac1be85890f9e473a3ead01d00160e4c6b8804900e202dc80f81572046436487b80791c16400400c802d007a0e3420d87bb1e7e39b427380b11f06141633281cb106e23a21c9c447231902de22187d48017408c812800b0d9a1b448138fb106fa02dc0a1922a816f4094811800b0da23ec4366902706fa48ac90c90252046002c3688fb10d9a409c1be80b71ae2420c807838f119a407420e865f029a054c7368e0b00e6138c05888e91156486c42d8905200245d401b847b03860424068400ba43e02dc6b8800b028643d480088cd203a4884124921d2106403c1c79023083a409432f88ab0a0a24d446486930726142c7d88f8312aa00148b5400ba43e408c812865f119a407405b8d712106403c1c79219001643d4800921d083a22ac49a8691245b170479f9225807a01e290fc0751f050e4e1c99022a43b138c26f8e6d1216407a005d219016e35c4841900f071e408c466901d083a409432f814d02a639b4705807309c602c447488ab10e22324482812d22ea002c800803708f645ae1e683a68017197c20e8d712106403c1c788ab126a1a442d9890511d2223c457894311ae00fc1da894508e20f1c287921b1f623e0c13089550d6e002c3de8537077645ac80f521b807e420c807838f219e3cfc7c18035039623a444788372192011c12e808ca433233480e9023204a197c12490d5200201f40a681531cda382c03980372439233605b8d712046409432f8157119a45ec8c690f724321b44016803d0882400479f900f071a17041e6915c816f408c812865f00e2486c20e80b70d9a1b448138fb106fa487c9128143244243d40e08253200216247c18f3f071a407c13481cb09be0e461c890c8a44b408c3688fb10d9a409c1be92252457166c0e052299156489e482850ea44b408c3688fb10d9a409c1be86cb2042486c20e80710cbe05340a98e6d1c16138c9129001071a00dc23d88ab1192241490486850a2948960a68e6d02a6382c058921b09c6408c32f921f083a01c401f90cf1e7e3e0c01a826903964324444888b111a215c85f88ad22ea0e3c0e1900f02120f7c06884710761141620e90c7111a24d428288aca4471a4486f9208816f409405b920781323ec205bd0232436107432f921f016e050c91090f52002094c7c18f3f04d2072c2e090c9233a1a421c9d0c3072640821c8c88f11d102de811865f2436487c20e8071072243d4800838d006647348108393126a24e445590dd09ba138c736813b016e0064705807712ef482412985c11e7d0e4e811841d0d261a443cc85c1204e3cfc1be825312ed0e4602490230cbe486c90f841d00e205340a98e6d1c16138c01780b1072240041c6847b11d222ac42d8935120a0344349917502121e6490381c2872302c420e80710cbe32d465c803f219e3cfc7c1826903964324444888b218e221c417886d126a250c1c9839123fa25a434986b706520cac3cc879b0f8e1c044bd521f8492488486a900100e200cc90f5221828601f290fc24921aa400403e921d871a408c20e814d02a639b470584e308f622ac464890524121a2c28a521ba03a0264466521984920944872c07f007a3cfa466c15720463ec446686cd204e16548725217885e10cc80f817b1ae1485637386e3204e40843e7896b0bfe484e20786c0a423243c496520f84d24322906c799240a1624813520b86fa0aba904c47b0755481e1be9026a40b1e543cc902706fa) (ReplayFast.packedGroup 6 0x459c8448377055d1e9e34e866b8f5e1e9c8f191dd0e3512361a9891c809b1064026447588820242195c47b01a10a7e1e5823f8b7e0ea2026c47b074d012e7c18005091a438c79f81531c1600bc0ab901d029a39b427180b100e6216c0a1867b196e32d465c8cbb03960a7c807844100b2420c048815d02f60974918901f10de21ac84f887b111a241411f90c906520cac1fa83ff0cd219ac4179025009601344a3917722ce3ec417e82151062078c0f088e70e5e243c23a85150a1e157c3ce429f800a12348718f3f0396054c705802f02ae40740a68e6d09c602c4039885b071e013c415882f1132210443b886b111248c40ae829f2002106423d88ba853f00148718f3f039600bc65b8cbb007e48e48728fb1128a0ed410a8955078e01bc8128109088e251c049808f07d612fc12e80552042070c1af916f053e1bb4813448d82ae40740a98e0b1ae248ec800847b08320124017814d1cda02c40398f83091a409490380050cde0e3412b90e30d3e3cfc2d981cb240a0eaa91dc005240e48e612b90d4a46f1db42cd8828a46b2224058882ea45b02c473652239052209c90dc7810fbd485e1ab878d0fbd44f62ea913ca42b1694304520d90161ed28cec4090d3d45ce8b9822d044a45d68b3808f0126015413882faa2e70ac4155837103560ddc1369159811e015417d50e58b66175c0f190cb8436408284cc48f0769216e42d8f8295e3092486a485b90b63cfc0a98e0b005e053473680b102ae407427180730492092c0e58fb121aa01ec8008017071a106423d88bb201e2bc46b88441210645dc0ae9025246219a490b908d90da100a578c157203a054c705824910b63cfc86a900108f610641c681cb005e053473680b100e60014024848d106e4094469866f0756287e2d9869e91770e3402783cd106e234c1d3485ba1c60012246c157203a1064219866910b50ff627388e910e204b21fcc485091a1c6a1fbc4df0a1d0fc61dd8241074d02de2df83cb016d090646a88c8845716fc1eb83a8816f0ea42f988c911aa0ef2044c5d10e35002e39e87b4800f2354420400580164074003841f07f20fc481180b721ea40040448d710482057490b817b02de409480f8e6d0852403c02c917707ee382c002803b04b601da002ccbb196e02246b880070482485c812894702f2408c1f883f9083e002c80e80b721ea40040ae816f1cda05ec80f8429201e01641fb8e0b022e02447c191771f62093412e916707f600f416680eb08e208ac49a8939218e43748648005213108ae811800707e20fe420f800b203a02dc87a9001011235c4120815d242e40940b78e6d02f6407c214900f00b20fdc7058f8322ee3ec4126894707f632dc65d8a1f2196409c115902087ef00dc23d923307ee21ac2dc90dd21190fde90d923281133e0c9039023016e43940038431203e22ec0b98e6d0866409487a9001001640741fe83fb07ee0fc490689731e7e00e42e081cb119a1a540448935127220ac43c90dd015a02c40f283ab1c160b04238803b01d125ce01e825300ed22ee7c180b7117648d2466c5c103961a548ce90c89177408c05b90e5000e10c480f842d201e10cc81290f52002002c80e841f07f60fc44668fb1242a48b445d48cd8016407405b80070862407c21990252046483446687b7010a2bc40438afb0b060a8c0e042418482001a45dc0372445071e2c18554816f053473681531c1602c40a1800b203a001c20f83fb07f20fc48118f83016e057490b81ad035648c4812886f10d6427c2ab888d21ba24148ac9001072a00fc86a824912e635c40bd8175203e10a48078059117602448bb902104ba3ec437190c90d22071c2d9802b076a119e23380be92e70ff41fb8972a2b300dc23d92090a2a16e43ca8799204245cc8134973807e00bc024882f03963cfc8679206816f001c05b8d71048325cc84182411f6102de0a98e0b0286002c80e800707f20fc481184330862409480f80b7200200dc23d9159246221ac84f90dd120a48248ba85150b721e543cc9021204e484e3e791bea40b20dc469496b92d61f3c90940b7800e10c480f842d201e10cc8128143001640741fd83f907e2408c86a824922b248c4437909f0aae241405b91751e7e096c902916b0d2945660428006816f408c0038431203e10b48078433204a107c1298fb1242a09241fd83f10d2216cc1ee8944801b1f3c2a7400ba1ee4004811815700f200f479f85c1002e01f412490d91c16001c0059217204a00cc20f83fd07f60fdc1f88f8304b6072c8bb8d710862012480f817322ae39b43ca80b10d2a155c419400b800e107c8c68d71086610c481280b7203d001e7c1800d000e35c4005815d02de39b40bd901f09ce456480e807321ea40041c6902308361994201886d246648d68748e0a845705d40bc916722de045c166876f04560c92919c0b1029204b28acd023000e35c400690f52002002c0bd901f02de39b4273815d22f6436403e802d007a382c1248f3f1f0625de2e080b108360e3403986650396100c47488df10da21f486e812d03ca03341d5400d8016001c6b8817b203e05bc73684e702ba408c0ab9231203a1074736807310da21bc4468f830cca100c1c68013071e400480790d500b21104124809104ba4322003cf83001605748ac800d204610740388665000e40041c688e910e2))) (q (q (ReplayFast.packedGroup 6 0x407c1e183c1204a17ec251839f1cda054427787bb027e104493481810f1e163425b87df159a409a1cfc24724be005c0629001079a403c1e38d7108820f0424983d720424214812801d12b2407c80e80051da6382c0878037071a01cc058923510d621a443888571222150c1cf80d0a4d7106c1d342479ae203148008e0b000a3b4c20c847b048e01341e383cd07ae403c810844100b2420c842926507820574812901f0926137c2b09245085e14f44708904848f001476980a31f6203148008e0b08f610646b8810f006e2344467888d10b242fc0689245015a003c058901f1cda11140c184f5012604740a0825d204a0c9c7c18669048d497e6b88e0b018a400401b838d000a3b4c80e925f08820164051807900f602447d881510492095c1298e6d20463e0c79f80730162106c2e081cb243a222486e882f00ca0ea2566c7c1159949a629485270e7a1e0c38d526787ca421235dc4e9094a15dc1e286bb0a9d49961cb83e512b1498e10d821d1e7e49868678fb0a4bf407470580c5200200dc1c680051da6403c02783cd014601e403d8fb102a2095c1298e6d20463e0c79f80730162106c0e585c1106e234c1d45235816248d23c6c78d06ae1f62026c0370099497612b807aa1970d7c0d340c5a19600fc1ca80051da603146b8844100b2028c03c807b210602447d8815b026e04cc1368253082200ac2d781d2a4b309a484e40c5a196407401f80051da6403c1c792591ae203141d88471014601e403d8fb102b648a412b8f83203e408c03a86650852137c20e8403217e4912914c39524b50316040900f009e0e3c0028ed31c16043c01790cb203a00fc1ca8cb519720f1c051807900f63ec40ad824904ae094c8118f3f1f0610740e580750cca496c80f84df0ac2031421488ad1156237c282888d1082236405790c9048a01bc1de82010682086444940c58cca01d40e5841d071e00fc2159229115a1414238887b018a0ed42d981e4a4b7060c27a808f0126104400f8271248205022e8c5d10bba1c6a92cd00f071e432c80e803f000a3b4c20f8d71088a111c80f902509be158492c83b108e2494c914c07b04ae408c7c1841d0cbe01d49145259888a407c26f8447204a107c027838f007e001476983c7014601ec7d8825720463e0c20e865f00ea237c46c80b907d640826b8c0051da6025c6b8484d922a2132865c03f24ae001476990cb24a7028c7d850cba4a6403c02780051da6382c087802f071e00fc03980b1219e3cfc7c181cb105a210c8655257890e49561ee83b0a4a739b40a890f4a19700fc24383b1078e0fac865806ea4a300fc867524f8aee1492270c1cb0cca091486488ab068213848a8524da13e489a925c42f115525260478949012149261a9833084ef09dc13c82faa48f06140c382fa92930d644a452458ac20fda921c13f24831e3c19851bf895611ba2e7c3b10766173c1fc4543885e0014769816109ce23a42a1853d0cbe1ef43e0855b2046409c3d691bea47f0b8c0c6523582c248b6273812ca343163429241218242468290ec25d04ea40947c192078cd243228fcc447011d479e02b82fa817310ac8f34089817202228e7c3570f1a0cc28c9c48f0761429601081f481d70e5c8c940c780ba0bea044c4a108dd012e3378abe800b0014025923d075a031c80e8089046647e46b8917b214a03ac00b900f210a1104841809102f2180e101827c818f012c002923d018e0f1c301900f23f235c42208059210643d404883c302f2400410683d7239e09f2842c43f210947c62af850c8c070f1c00283d1079a408480083938bae2512063c04b23e2031c80791f91ae2487484190ed21ea05740b78e0b200239b423d84192466219c1d340c7809600148f883ad1e7e0e3c02791f91ae2031c876807921ea382c00c801720023e0c23d808f083201d40e58407117604ec9164089800a012c91e808923f235c48bd8017214a03ac8078441210602441e181790bfe180c13e40eba14a001402583ad1e7e01f47c181cb00ea43dc800838d21da382c124917b003247c491e8fb1009e03ac06383930f764094736923512a942961f283c721ee40041c6804b201e013c2c780c7231a06f420384c70a4d031e002804b075a3cfc03e8f83039601d48768e0b049248f47d8821523e205740bd816f203e39b405884e7106620b4417887b108621ac0f0806f018e04b21d6c259007a01fa044d1f1000a012c91e8fb1204208741d6808921ee01f4871900104923cfc7c181cb214a21dc43d8b51218e23441489206875b0014025923d1f6240848f88cb719760eb48fc8d710882016487b807d21c6024480082491e7e09747c181cb214a21dc43d90c711a2481e86483f5045547e6002804b247a481a8f8c005009600b4018807f04b23cfa8c9c66f23f10eb61f78395007e464c8f88407075948f612b807ca47716542945177888e45da918c673241f19c438d52058f5a1a828eec6690396483a8a3d1e30e3619cc20845e18cd222ba05bc42b016d13b6337843f228d0226002804b196e32ec1eb90010b1e464c243852d09da13ac1d787af011101162f0804481d70f3480085d7090e0eba072c0eb00320392872c5b10f4d226602c844121060244136916706ee1a6609181c4875b17442ee83ad23c614ac34c841090df13dc38d485ba23209d44a3817902ea) (ReplayFast.packedGroup 6 0x157447584549da70014052804f000a10841c783ef007e0f1c73680751da6376c7958e9521ee48e47a090f51e8e10740a1814d0cca391405884e3013622bc4748d3b11ae21c405c812d1e923cfe0ae91189da70fbc1e380051da637ec75e8f3f21c63ee279fc075009e10841c784170dc2199487b90f51f66050c0a68e5b0162138c45788e911ae23b443880b9077611540968fbb0926156c2b4855d02ba3ef47da87cf0aa53b4e92883ee9cdb3dbc8678f20996f109c65b4e0b8396078a6b8c8d911dd0aa61549176997311142a842a980ae0aa21fec0b107f932de2108423084a3b4480c8faf1ade404c65ac17b22312b360b787ba8553446413a916706ee089c1544971814a001247ac3972365221601c888503dd1e6e1c685b90dc645720f7c41b2179003e0f780e4800b003c0a190e9000917469218410874719bc36340059ae20e8c2208397001e00147698e0b029640740a28e6d028601e42778411001e050c00c87bb027e060492043a3800a3b4c0078e0b028a39b40a5901d09de174480080330286403c1e6879b003200f409f8f3f064e028c03e83a31f611e6e8ea800e8ba3486400740c58e8649c205ac0b505f502ce90088ac801f003c87480c4811300ec84c400f800a03140a78d710166022401d800f0ba2408a3cbc9710f3917462208059072e420c871809100f60d6412b818d05ee03f4081908704fa00ac30281d2825f1b8c8e6400f800a03140a7812f200235c4059844100b20224841809106b20634081908707820f94007412f959a408c0628159203a10747c180051da600ec05980891ae2110402c8397203e158484185d105ee03f40819087005616b40e980a324c102ce06280051da602cc811803b00f6095c92940b3818a056480e879b0112407c807814f1cda001476981610ac232d465c804f00660f342a1847308f23e0c20c8429071e138c03986651156237c45788e91192241446c891110e20ea428983bd0a7e04bc2db868b0f2e1e641a2890f016625e435887c48f37403c3cd8f82907f123c1f583b08f37013c8008cb72002022480f8429071e03140a78e6d000a3b4c0b08159203a158427180730076030465a8cb9083a199445588df115e241446c89110a1e144c29e84710f2e1e6c24a83b109020f1c47a83eb077a20fc2f890208b5316cc4a240b380e619944748871111e16a2044cd71088a03140ac901d007602248008419006602cc02c84a524ca0f14810800f2046498c7c190a30492096479f81cb045616fc0f3d0b503c5003e81090c511a22324446909f1f0635c402c8397018a056480e814f1cda138c01d90830122057412e812d015a003c01592690bce09d47d840b38112400401980c502b2407420c838d1ae211140a78e6d09c601cc04080051da632d465c900f009e0f340518fb11f06428c124825704a6408c79f8665039617040f383a902ba234446491ff10f62234415842b03c6432412280b30432084c8b5c3411125428e0629025807601ea2f0c42b0bc132ee0c2808e811303140ac901d0112107465bd023159b001476980a321aa095c7d845dd8b4a1c6a2e8cd7100b2024412e908302ba435412480c502b240740a78e6d09c600ec06080051da632dc65a8cb9197619940518fb1219e252479f82fd006245ac0e590c91112222c43c886d217e07940f1812d025e143c39882c9042602cc19490a28b532b3409641e7871e024c08e921d204a223421588ac81130e546b88445018a00ec65b8cbb091e0ed40f390230bba16a42088089246116a627984f10ba1081e2ab88ac83cf4a046b880c50076123c1d883eb2042498c92a900f009e0ed42d983c7072a11140028ed321aa09240518fb1219e3cfc7c181e70062072c332805703c643c443b8879218e235449c921d01721a4481286df23a21b220f3c02b0122079c2d4820703a54a066b880c50076123c1d883eb20424954807804f078e11140ac901d029e39b4271801f015a4a040ae812d10d6236405c9025000a3b4c048827524a54a0600f8445011d49fe2798410a4fb00e42e083aaa4f7243c4bc87c4a4f31994455527791b2237a93ac4a9078149ce01d814f00f149c60f782d0a4df1994457526d8f9e1b0292ac48f24a946ce21f91b2a4d3199412690c8a4bf199486445438832150c1d34acd801e432242ac15100f117ee20c847b009a150e8ec924489471e642b68516873f0c143ae424782ba04b2067c5b922b9031670580c5200200dc0028ed3048e407492f8019007a3cfc1cf80a31f62033c0a884ef027e01f419383a38492095c8118f830836170433281cb048a22141d440cf800a3b4c0518fb1048e497c01e801d002e40746b88e0b021e03148008037071a39b403980b1019e013c031900f0882420c048826d04e209d47c190250cd2075c80f818d246a139c21782e7095203e4843886b10e223a41e0885707ca034411a90cd07462b420ebc4e9094a075c20885ab0789075e25292650c120f12067ce0b016201cc0028ed3073e091c92f803d1e7e007400b901d1ae2043c0629001006e0e340eb886b111248d480f844509d20244208825d0cba3e0c0e590c91056210442a806f03b2033a0ebc0b100e6211442b81d7105d0e7e123925f003a005c00c901d1ae200147698e0b021e03148008cb719760f1c1e683d7201e40844ac8441210a)) (q (ReplayFast.packedGroup 6 0xb6c16e813f04d60c9c121450188aa140434644e18cca01d445584df09c6137485e8ed315e2053403e807904920064270813b1e8605ec69d45fd88260e346448c871d5639b46a685c110b63e3432f86cf08aa45742ae82491f0e01ec222817b231507363a68033071a3b5465e8f851e8243b403a86650b82072c1278e0d1c1620ac0e690c90d22091410c80af0d5645aa2d1c5c11e9511f60f78f411d2a01348768dda841f013c019838d078e026c05290d90bfa234446488d321ba155c46a8847077a0eec107847d1ede3af46ad8dfb1f7201d40ab917b21c6006479581cb105602c45668e5a88fb436485e90992432487403a81cb105602c423e807d04ae3b6c6658cc91af247d473a447d82ae054471e420f814a19ec10791991d79083e2f788ef014a026c0198413071a0f1c85e90b508fa168c26284c70912083c3d385c11cda3a5463a8c771a7601d43328157037a47cc0bd88df1c8a139c7a1420f8dca3b4c0ab917b038a06f403e801700360df41bb82a3054e334c6678d7d041e459a3d3d0bd073a0e3459e90bd0cf6055c8bd81c5037a01f400b801b06ee0a8c1538249041e195434885eb0cca1c3c38c91671a99168e85e80a5013600cc3088413071a0f1c64285c10f4e114c37286cf1da629fc5ef81570c9e192c2938b5517c2137410c82130ec622ac4ad85a3125617da23ec4130136029485a8493071a11c42308c850b8211f285ac3c70ab6163c769845488fb11c485e80a50066104c1e3847d08a61e9a642ce6d00ea19948e847a7871a1e9c0ab8b3d9d563a54332824f22b91e9e03e852d04921e5434b447d88e21d3486c80a5013600cc3088413078e11543678ed3216a055c49f85c100fa14b423e8b3d04921e540378695042619942d186630bee321490845fd88260e341e383a9074e16cc238920f23c6325464c8ebd1ab63ee40ab858f22f6149c00b801b080e103c04780910f4e05e42d885f90bfa09f28f1d0bd243201d490e81cb23c6163c76d82570d4a148403e51e3a1b242648f188d7105a02c49188edb1c7a490612b815100f948c60ab8527247a13bc73a51e3877a0eec2f7849323c6317462c8edb04ae1a9434f807b00fa146c3d7801908de48c28f1c15722f6149c03e923d002e006c203840f199633246bc80910b620a848f187670ca92cf6238810900ce032c26a86510ece1dcc1698b3ca43b3d1c8078e94a4333aac8078f8aa41f0f1c20983a708e20e340f78e6d00ea19948e88ebd24033cac8eac03d22f5474685a90bd1d2a055c03e82490b1e46ce293852d09ba1e5445589350d2542f601e90cea16b1b3c769815712e6428e7a48c7518ee216c69d4ed39da63492736ce6d007a3c820e6c1cd0402432284ccdc3201e384a811c88111450d561aa891ca04305ec0e14cb989d232e280fc40f0d3d407602a90e69f071d748948366906700ec0ac807e801f0014052800f000a20cc20a84171f063b3c7d690032012403e0ab923c9f073e0c01f8ebd1daa3b6c12b85d700fe0ed429186a49f073e0c87b8fb2a00313bc09f4f83a1ee4002419c00f10660fac8768ece996f43b47684833801e20cc1f58ffe9067001465b800f078e0e3c02783eb1d9e3eb47038cad195e3dfc0178075013635b441990031f06403c22a88ed203a178442d900aa03b138c26f8e69200a242e0a6890aa01f32bc656855b0aba15a4802900d02f611141be8093038609c413681238246046c17d4f83995e32b442d900b0d9e1b64804900d247a095c2cd837d0eda45cc156882710521114138921a906701d46578cad02ae45ec2c791f300fa48f44b980171cd209248048f3b22ee02c433281cb2016141441986cf09ba155c3498f3f8f2a14a2769cc5918ba1b3c3728edd1dbe111c4a38275023a024402a90e7055e4224324835d0d912bc668b8c4d189e216c73b493f987a30fc681885b1c290036221800c8807100c85f850c90bb1d4432a48418d4a1a7c3c1920e8f2f175c856466d888a05ec047448f888a496a194c17303810b0e1be81c4802b0df4158400f800a0fbc00a800f21da0ca2007c00505860294044800f091e43b475e448f800a00c410d81e121da48e476d400f8cda123c01f8ebd1e56054c08f800f00fd19b601f90ed219e3a522dec8ab11d50b0e05290ed1d5500561f78005002a40547db8e111f120e3c210804f005e0b0c194c0a51db10b0e03a803f21ee48e481590f5219e40ec20e814d1e8a39cc096c0b109c6141200ac3ef000a00547c08faf1c1200bc09641e1849e24fa096c03f24724354867901704923cf410d893e802b00140528ed3043600c4027800508420e3c1f783c715e23e0c03a81cb127e3cfc6498c971bf63af487a90f7028605347d98e5b082a02c42718833002a20ac417883711be21ec43690bf108223ac46e866d1c1607848fe812d00de0ef41dd85bd0c260b0c19480f5019617d422a885d0a2a15a43cb4f3f800a00c410d893f039601d40278421071e026c87a90d50286095c76d8e131af243dc0a6902d1cea105405884e3002a20bc46f886d0cd204b479f9040a00348e4816493f882e1b8433285bb0d22382c43ec87d127d3e0e0278421071e3dbc7558deb21ee48e487a8f851f16050c0a6841d0dc2393c03980b109c6026c6a68f8322323e347d8c0b90cbe49da7c1c4e302ba05ec0968f87213e) (q (ReplayFast.packedGroup 6 0x1f1a95ac34f07054ace18b82d2a5630c5c39c82d0a55f0974157511d8e8a037c88e48cd849e19a413488cca55b0c744098974926f0c6c0d98936909f213c48b495583962552955c05900554aa633a8410a04b0e5c81252a78882016484183c102ba124c29e52a588764a2a2c3c58708b146de22291b6a54706ac03c52a1862a0b3a94fc0a91dd54a760e9802a8d73016447986b9122a100435949d3887a274a7c0c4151f014a6e24983c4a533014405c529784ea11d22dec5bd08a94a5639c915aa527362404b8eeaa397005c8e55291885649c2947c6b51297223c4a5528d8b4a181a945c59908b1495621a9254800f001c03752898212156c0e15287802e01ea90cc313059d177e33492188ba7177c2e9871a9227023c048815d04ba244a35cc44111e623ac48a88e10a7e14ec0ae8493012a0f1412e85ef0d714a160d69082a0b310942119058a5071094209804d22aa0732097c665025d469e2bf91a696ab00cc1ea8b54a503162c22b5277886a162c92a5271809e0ef2937c3a723b21432934c1230385498e2cb845ea4c312bc22c525b82de420a237c3db076102f605e846ea4ab0f8422c525382f6420a4acc39707ba2562921d0dd074945ae8b5824486670c0c199523381ea2542918c3050ebd031e02d80c6a43b10d421b84aca4331f043595211807e0ed2907c0fb09a547f610f911fa23e1d82811c21f20460b2a8fac34f031a0b9c1c151f380b211041e049c7887e271a8f1c31b07054746472895ca14b005c85251a7886e116289fc31b227d465e0c782ca804b00940fa518b8b1e07128b9c43b011d42d6391875ea15f15241ae87dc9a8b42bc69e8d450b72351a857d0af0b7e17046d650af9b1216ec6c34b538dd21b947de46378c6e2d4c30d8b4e84a309341288f208d2f03d4453468f803601e21fac68f07ea1a5a610c0a7013630825a6c3d9169942a643688f0a1471d94414504781fe00aa499c38d12652f6604d80a71ab91bfe8a5874b068e24fc37f88a897a714cc4a84b4d87ae0f4482346298c522d321cfc725073d2d964af894c8c6f18d430f8bd88c3b1874319863716c918e63aa87530d8118c602d83c28c5b16e42dd8c78816b010407280e3057202d2314c62d0c6218dc3148b5e8c6318b45b3863117fd18b631986390c5a2d725a6cb4d17a62f443178bda97a718ac31a8bd2969b2d445a986271699426632f8425115515060ae84930a81409602c89589f63232c0264f8189be108c4574f3f80ea49ba769c051077904d63c381349cdb13bc0a880790a5200641aac13f06aa04ea704c43b08b1330e3e0853e997f006403c4cb7863e08d2659c59908bd32261f38c85807e0ec2627c4e3246530fe12e909a97c3476428a4bdf874e47642874b5588260e9a59ec66504890eee02783ba95e31c843ad4acd841a182253fc7810a8e435a3c2c7150e1a083485747838f061e14208493f868e1f12485c61512ad23fe13c8179012522e626f84151159149e0ab8526916f164c22e48958e4a1d822edc34b0bb51e9e0db838288eb016423a463b8ef21f122fec7290612450a280cee50f323baa270c33f06d10cce0658114826b04d4199449b8eda166c26a447d8cde1a82231c7810fb5109e00b83c287f7137c8d343f789d2110c20842db871e3ec2107c55d08a9061631d883511b5003e002800f073a06141f741ef86ba1f7a0e6c5690db211520c2c38d078e00cc0e683fb083e10842118425084e32cc6588faf202640646b782750126251c04890bd030e061400b8f3d21120bec03d82af0492095c1bc901720361704372915c839b00cc1e381cd1f02029403a8faf08260e347688cb71c1242f479e81ef2022013423d88d11192233c2ab887b111a42fc107901704ae48f40a1814d1cd6138c45585150cba1e54350420f8396104c33285c1049e1a5486481e30f320974108920b203507be85e8f3d00ea0e340ab858f00fa48f412490170cca07bc2e088d11192155c455869509ba3cfa0e6c03308260e341e3804f041e026c05281cd1ede3af47d98d5b00ea43b46fd804d11920b6c45586650cd23ee47dd90e3088e3cac0e5882b0162396c0a6816f232d0b6e27184df1cb6242c7da41cd809e00cc209838d078e42f40e682db1192233c46a90bf0776118c23e8edb1a4a095c03d807d003a00ec0a18dc302b611ec2478ed70aba0fda23ed09f071a43b424d80750a0222ac33484e108f9140627184df0a0201e491e801d1af239d424790348a03053473a8d17189a313c7388257088a45ca270c4e100f248f400b8d7922ee4102270c47b00ea427c019838d0286053457884e323fa02c4455823d1175126e6448c871f1635346f58257247a11ec0a1814d22e6393c22284e3246642a47c344639daa3e148168f4121da01d491e81cb1c1a053441580b11cdd0b6e1d485b308c6013416d8edb1b86095c81242dba1da30f461f8d0305b6384a23ed0ed127d118e76a8cc3197e40b46b982db84ae48f434f840922e5073685e804f0066104c1c683c708fa234446490dd0aae21ec44688d511de0ef41dd81cd0bfa01d433288ab09c6137c16d86cf0a02170474a8f431c8a242c69d42db8cca104c1c68075115642f41e382db0a0217048518e9485b7199403a88ab08c6137c27184dd1da6138457888b71172053447f889500fa01e424d82490032) (ReplayFast.packedGroup 6 0x3b7c247900d007a25cc8bd8153015b40c423d8e1680c7059c6be806102d6234443d88c908e201cc2e88edf091e4034019838d039617041278e0b216e018c160882b015a02c470b803b02a603a20b5c5d11dbe123c806803302d600141ea80a707523ef42268e1708f640c480790bd039111362e890ed1dbd07262d1904282d7174476f848f201a0476876843b1c2e11ec0b5406182ce35f42e88edf091e4034019806116aa0e9c81383c725490186039848f201a00cc1c688c900c200141ea80a71f7a3e3c0e48f4b123240c4271811d028648f482185c1049e19948ae844d115524660538fbd02ce35f403985d11dbe123c806838d22f646dc80780172072410c8bb84e72132411208ec1671afa018400280a71f7a3e3c46790bf119201cc2e88edf091e40341c684e30a1e112c2ae88ab207219a4222817b023a41120e4c061000a029c7de8f8f119e42fc46480730ba23b7c247900d071a00f4871897322f6410c0a190310cca138c455844b0a1d018646790bf02ce35f42e88edf091e40340308f4b217a00f487190e11f7a01e48bd90431f1e09240a19031025e138c81f850f0ab60fb470440618ba23b7c8768e1702ce35f421d8061029205ae45b903080c3174476f90ed1c2e02c44678859119201cc247900d00660e3406880611056072c7c7416780e6174476f848f201a00cc1c68ccd19a2012404c80871f7a050c0ab8153217a40c470b8f4b083211ec27180b121962324467909f1056216485f8c4f12d20724068850f02ce05ac0888918a197174476f808702a6385c247900d02ae40c423d84190136409c01992e7074d432684482b0938f12941f289c6a037137c2894ccf80b2499243ac399230d1746247900d0066025c05280a31afa409c7de843b217a3d2c7c781cb0ba24114850827522ee047422e83c7002e05742ad807900f6050c12482572086106c2e090bb03ce233c108806710ea432c15745d1812e35f40518fbd1f1e029481390bd1e9610ec22e845b078e333c821825700f600ec2e88e16999f0f1c33481cb091e4034019838d0b82093c85d915d11a22324365888d11aa40fc92f83e30d564a4480d486b88761eee1f0845a8ba3123c80680330b1615fc818903908f6052c2a14579803200743dd81810ba105160a2923483c300c40f0448f9f1e333c97985792072123c818901b009e0e3c03a803f21ee436487a8edf1c2e050c0a880a3005e39e47de92350162433c4358f4b039620ba2bcc48f2062333c2a2c4370af1123e80d838f25ea410c3328075083a123c87a85451afa10b497f88ab09c639e22a2c07525ea410c332901b083a123c669903921aa092401f8ccf086e431c1c7839526063b7c0518fbd2452433c73c8f4b09c6072c45590c9085609748228093128e117485093010a8a0fa4954860aa607333c1f3858699a70e3c26f84291155123e87a890519a639e497f8d7d02864bd4821841d199e0e5401f814d1dbe028c7de848f2072491423883e707614bfe04b814d1dbd334e97a9043083a406c027838f00ea138c6698d7d0132025c2168fbd1dbe00fc0a990cf1c2e3d2c01780b10a09334e271901b199e10ec669904525fe0fa485052ffa03624140a184e3199e10ec6699045128e4bd4821841d207e4bfc7de827508ba024c2ad93010a1e43c42389210a6031b14361835d0cee15243ed52ff926a4bd48218665199e093437186910b664bf61f3894499a74bd4821841d009e01d4667842b19a640fc97bc3d105b5334e1f4845a875f16cc1d74ccfa5ea410c6698ccf000a105c052809b014e3b7c6be8fbd007e46b487b90d521ea43b48678e79206209240a18e171f1e3d2c017866503c240fc42d90450d9e4bdc49a86910b66251497cc3df001d4bde21284e300e6105c84c91ff071e0574841901a83c3086c0f052f5a5ea00fc2eb903f24723ef497c92f72036013c1c790e31e9600c47c780750396028c76f90ed235a385c73c80b1105a235c05c904525f70f9c85045d787d2175c1d952f9a5ee406c1e383d1072640fa97bd2f325eb001405390d504ae3ef2979c3db25e310d422d41e783ce0ea2043c327032a021c973c3c71965021e76f8087064f026c0024087a1ea40341c68f8f00e243b403c92e71c2e01f400c802d007a40c41248f4b0832013402480990396234446490dd1f7a20ac446923d0162410c73c8665167a497c1938087027e137446f52eb807e121c1d852e7a5ce410c80792eaa5cf055c03c803d1e9648bc12490ed1c2e00dc20d85c125de40fc10d822b11a221ec97352ef87da32ca976c43708b94bae04c8fbca5d3137c92540cf871a033a973ce0b1f1d4b961e880b88b0f10dc2c349199152246404d85748d9306bc8f146c38d921024361418fa59a063c1cf44a7894e1542971ce3d02da3b5a164c72f05914b8629a9232a5bf08043558956a5bb1c8431792db861a1d7296cc30d0c6a1d8a96bc35905094b5635387c4a5a7122c16952b7868a4ada8a6d14d0f8d4b462cc845ca59f03c408a52c18e4a4b02462c71f0c6a1d723cec72b05911dee185871f0ef60da4462879ca59b1c9416352cb86224b2639f82d0a4631c9491852c78d5a1fcc3be893ea58b0d6c3ee52c38ef21f1a37fc2010dfd4b068949230a57f22f495ed14b0f8904b601a812ca5770bdc14252b98efa1f1a95bc77d0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3294091867f0dca3fcc8cf815d004919fe15b80591fa601544a388ff088e45ec7f191ad1cc6138c6538ca50246104c1c68f77004a3cfc0ae88ed233e11542b48ff28b6f0adc02a917b128e23fc0bd858326ce16dc37086e50cfe160c3858715195232ac3dc92128cff048c8cf8b528b6f05ec2c19367088e23fc4a3917b056e01547d985b71902048c8ac919f21a23df42b487990f6e2d640338ae08b6f05ec2c19367235a45ec15b8fb300b2008401986650cfe16dc12d807a8cff104c1c68c9f189210842718f3f11ae23b422684550bde15a44b58caa8b6f160c0bd894711fe111c0919159038643449b281f5263a07c215bd1ad128e23fc22386a7006619b4047809102ba05d412e80251fda039437282431c9a320c6408f7d25fe048c2cd916f1bd2054c0e242438dca137c2ae842308260e3403a866508063cfc45c88ab08f211cc488888d119214fc1d4874b0b6e1a1c1c88243056e0d143be927a81cb15742118413071a4cac22a866511da39346418c81119619fc97f812322b242ec2388de901ca3c7a7f6d17b1f6500968bd91ad194e32947f18e631eee048c8ac92ff0cca37fc0a98077049200943728ff3059b166c8b781c4804b32946538033239a40347f685b30b823cd48fd82cd23d200920ddc0a71f710386047801f01c20c440dd536989c611ec0a4850ea33f166c8cf40e582a60b34072440388260e343328f3f1156100c47688c908aa1a141d2532b89be083c47688eb1e7e4caa9b3c7570ea6154a9b2c94711fe111c15c831122b114b63ca84710a594b362df824b25994d8e4578942a6c309748e1527980ea49e29afc15501c51da617d91e90ed21952107c423041d4d764078280a6b70d341c05359869a09f29a3d3470009437e20d83a921be1a529abc64107894d5632f842b115543fe32f842b115d0cae02690ff06554d4e1f292a6a6a30d443ee534f814a3b329a6cfe324be39829a5cdff24be36da9a4c49307754d1e0539345814a3af29a1c0750cca334a9a0c76d0b1a1352925c76d0ca91aee1cb86ba894301d4925400d89420032822c07320894cfe2f7933d80b212941e2533b8cbe1a4a33fc4011196241c1d2867f0a194ce60ac852a8d771aec1fb496180e64992496c90f125a258299bc7b910414cd614d8a5c910b22148d5504589c64112988d31108a94cce468855707e94cc603983fca65f17040f3532d8e2e178a750c5c10b723a82995d25f1c994ca62e0931690cf219c0a25327899a131c2924fd38842108c7e953258cca197c7bd5323857e0ae40738c3882171f3c0855321807208fa085c581104d03de2f78656815f02bc029810b092e03da98fd1850d8d4c762d9824920194c6e07c82faa633235405c51ab8cca093c8d553178cbe4032840c6e10d9e3fda377c6dd0dde420298ac35304f94c0e22093028657051c019810f01620caa8e3c4450306471a989c6651c1621f434a5311a08a23aa8f4c22323d102ee05d8140a11b01cc273908d028922d645a8830a61f1f045e2413d82a213bc09e525f80e6497a08ed083023a11d2986c34f06fd41961ea83d7079a4192985c4070a5612fc294530984e2024c1a782ac87c7423c1f186089977015465d5307881e1a828bad17505ee252602b8948a60b0164841817512914c0e3aa875700b20f12046c27102f2023297fc04d10ce313a97ac425084641ea83fc6d50db241fa978c37d00c14b9e2a4854d09a93c7678e85631e214b7e2df92cd8396079a95cc7550789481e0e59206a553109436a8454a4fb10ac1dd52658846497e27388aaa497137c334924aa49f013c76f5235884a10848355229857e0aec09f5209923a04fa448c87f112209aa8ffc4450306023a8f7c58b0a5121be27c886e8f7710d43dd51c3888a05ec0495187803a00a40f8517f869624728aec7050e2217a28acd16722b121763aa885ca25f193c158511385560ab418c8234a19f10bc8f74c0b8be61b4c3e08c0aa1971cec2f450b781f225220f3c03903cd173e1f585ce917700cc45d509980e647fa466c41b11991dee3fd877a8bbf10bc2ef5045882e426245cc4231171178603a85e0839b10940e640b7807202da35dc43d0d7525ae221896a918b1114914468188021a020c7c305031d18de3fb88c4825f0934097461d8c3a18da3d3c3110f4d0a7e01c829e845700c41155043806e48224b7c2b312dd1b261a786c8a07f184c96f5039860a4b32769c42d1da540c61a292b8907f010c41f5027883649f244ac305112923fe22388fe92c318644b0500d883645fc1d44fbd8e7e456a7c7c73522253d2e20486a0848b19a41224edf879602e273cc3e325e1385e2c5845e9afb10dc8e14cd1869a0a0a666c9350d2914f626f853c9233157c66145fb8fb61b1a2e8c7430bc5168e89786c082e305c41b881c0891f010c8c9444d88420f3c93842c18b1638220e4c4e9249d05ae8aa845482cf052c2fd411d86b209f2043c3c9217501862e88edf00c239e40a680871afa05bc8d68019002e03a609d8407011d01862e88edf091e40340b38d7d00c210642099031204e02b62c9806388761172030c1671afa174476f848f201a01840318fbd014e0474813406382ce35f4030816b11a221ec247900d00663e3c0748f4b015a410c03185c1049e01ac70540ad8ba23b7c247900d201e43b405640e98ba2) (ReplayFast.packedGroup 6 0x48124fcc9f903ba27fa122c1cb04894ca61278e0a8a07140c1d253258942232215bc413056d32ee2228cba81c300e407053238e1e17a298ec39b081a1a84865869e98db21a4488853e98d710bc8464bdb8d421a9433885e88e271bac7bd46a38e121c4a28dc51b0d452f5e1be859503892d466358c6d05f51ace48a86b28c3b18745ed8bd70c462d4231ec1d90c794c5e113822105f54abe352919d0f2a11742ad8516a53715fc9765289809a233c85f885908f64bfc058936902ba4a24068527ba11e1962142c2e505c60a12934c7810e661ed2661c43309ce05b4661521386a21b1a8f4c26f23d14826332865f1d7147f63aa87510cb147ee15c82bd03e147a613982faa3af10ec86f50b7a16e023a8cfc4390d8d385e1f68e16a3333b547688cd31dad45c610d8e0aa1bf162c22e50c38876218a842ceb9110a3a92810c3ed24c5406e1f691a69ffb0fb48504ffb8b2e11727f9c55b08bd210e15c88429fe303e4092470d8e061c343a9933699f333dc67c91669fdf197c2dc86cb20193fb627d84109fd70df41564fd3a38609c42c1817b26ce19b402b84451fa53f5e0fe8fd5861a47f27e9c12322b20ddc8104f7d8b82437a7bdc56308a93de621888aa96b3223443d85c116b132a63cc8ca89eef233c42c80d49eeb17047a24e67a17e14523eac7d5009939963ca8e609cc7197c366868c9cc3164c2944e4d8cbe1b2c3464e058ea61b0a701c5c10b723d12700c439116d37a6203845a9b6f00649044b59a3562d647054cab8b824ccc85d4ca98d9a4cea653c6cd262d31263a88753104d05de0bb92689877197c36591cc8c6310fc2ff8c490c6230ec8444ca58cbe1b3c3494ca38cbe1b3c3484ca18b660eaa64fc59d08bd320e3b69222923b24748e78824990330e439d865a98971db432d4c49887e17fc84286590c6201743b782fb187709cc3e886c29873196c32c85a50bd502d608b80b496b308449574b5382860702570c40508b9120e244848291371e6444d49778d9e4c5a4b5c5612035122e32f86cb21850c963b983248243047c245935e8083010409049078852497a333c6d10dc641d2272c66709ca22aa46cc73b0bd522e641c87c482df10940b7410b8eda042a421c31105f5079e2df81e6819f1b8406746bf8ee6136208ec05908820f0c23a820d0239039607291ac8cff092403b45b7885e497a012c0250009090e35f8654804b0f54012416f8cbe1ad207bd17107e90096012934681c31b3c99440258066104c1c6802502de029c0708017007a00ec072866d01ee108c2db855d04861b3c32f845511da23ac465804d2695090e7338f391c06090c85d45b7a64a00cc07b842308260e342db86cf0cfe4d342018f328cff108c0198413071a48bc2c78157049240342e08e4300e6497c8d988c908e22d522dbc38d1cce3ce492f8403919242ea07bc38d1e6a3fc473190bb0b821b3c32f88c9201a4114124922f1fc50386053816f004a03dc21191ad08260e349928fed0aba137c99586e50d9e42047fe8f7b00ea100c79f847108f6235c4888e0301c2047c7ec934909350b363db86e50ad22fc207bd1ad014e05bc0128413071a3fb416686cf084a16dc22a855b1f6a4c94019844502f6494c33691c3008e015c12e827d06b60d342a985550382070c24984dd02a6042425d807b049240348e685b30cfe210c46b894300de49f435a821101ee3f5233fc38d11963cfc0268de88b6f0e3447688eb119641140268e631b6e05ec2c191d6859b3dec7338ff109c605ec92985830cda470c7ec8057084209f479f835b11ae4d242a9416f804a029c0b742b78aba091e0268243a3b24da20b7cff9084a104c1c68f7900ea19a40b78fef04861b5436c8ff51ff6091c2cd8413071a46b48bd8e651fce49942ae8f81119224445aa804d08e2380408f8153093606f4249815d0a79090e7bc807508260e341218247807a00ec0728e011cca4994464804d059a3f9a121d1ad22f639947f39265037723ac107416f9ff23de4334807502f646dc92985830cda470c7f38fd7002e015c8d6827d1cca0d6c271855311be124c46c927c81d3091c84140e5802e00640b7814d01d1038602c8441210611d408e815d041a4a6c29e40258066111c0dd80a7004a005c01e803b0cda023c048815d02de097407080e5048639346f4919925fe3dd2121c4230d4e090c15b82cd84b648ba072cf35110a3dda070c94711fe111c01980e101ca0b348cc8f74859b108c0198413071a01d433282b7245e163c0ab8249201a46cc2e084711c862d5493288c8856f39847998dfd09ce093c4bb40e19e6a3ddc2e0824f0cca4032012c1bb014e00940708423056e015400f91ad128e23fc01985b70aba137c33f82cd190201d4201847108f64c8c08f8c388cff312c6418073080611ec8768c3a859b1b9409182cd1c9a3df42cd916f233e07140ae815325fe37a2166c6e508260e3403a8665080622ac238847b119224141d486850a26050c07182cd1c0916de0538fec81c30adc02c894711fe111c211917b235a104c1c685b70aba0394995820f02ba19944768e4d19063204483812322b24da46f4815301c116de211852f08260e346518ca11cc23dd47e8812309ce199479f934d11ae23b446483bb08aa2d5486284930ac611c47f2849b1fd5009615b8055128e23fc22385b7194e)) (q (ReplayFast.packedGroup 6 0x2b642c8d75087602b4814841900de028c76b90ed01ca383c73882470ab6117242cc09900dd211e12c869e842f085c20c92cc908b1b042d191d28baf00fc2eb469386c60182037cfb50013327c76b800908b610ec04b8d74801302b48148845200a10643499035193e3b5c1e390bd24ba095c7a18f87002e00b401d807d1c1e050c23d804d021e025c7bb88d1119e234c6ba888d10b2211c84d917701a2097481b8009240e076403748458d2648e481a46938d2642f47a14693908a40141f392630d25211601c86931f0e093c64f8ed7198e33144228885217609744688b59012e0de41b98d750876024c84d810123cd322621c845c908b0f1c1e6915308b51a4e7c380610cca093c05690290f32107464f8ed7108a39c40a384e3113624342ab8ca90d261a5481b86df0b823282422c031015a40a43cc8c9f1dae15b420e8c8924e6383c0a5810f0a2e24344848557108a215c654869501a2035481b800903ba42841e3806e9943401485083e92065322623880ad205249cc707847b1912401264fc0ad205243b485e8e0f1e864db46ba8ca1200a43d491c8143029a40d47388f87083a138c64f80610f324abc28a847119114abe4868905111a427c8d58083189d327e6509005247240d485e8f43193e25b41f483db206e40cc05c901299434db46ba807121da383c85e8f43006a02b4814838d083211ec994903504ae48f40a1814d1ce202c47c38049039620bc4158909119232849575329a1da383c056902908f642f47a18035204e23442ab887b111a3e1c2e084190cca093c99491ab0d2a084412e920b23694db685e8f4321da383c0569029087603947388f8700e602c40e59193200a106423d88bb2026420c0ae92ff26d70f1c22d519388764c62021c043232502b69b58ed7015a380481b40ada6de40cc0568d7526d63b5c45b843520264db404c8fb50482403c81a536fa6d64bbc76b40ada6d602b476b536da1ee40128d9c47123654dae04b91d71ae94a661f392ea895f12bc1df5153886a404a281c5b90cbe106c1c69153119622bc2818e4ca36b1e640304fcd806e4a22371c6e320b6418c3768fc88dc71b8c7e386df1f991b8e37386e320bd1ad694c91b50d9617cc32f842b0d694d9e72e8fc502da35729b2c34d06b2070a9afd34d181a304e9a68c12978f2f1c606934d26bd2f1e3f587f30fca2f1a609c7ff18254d3640287ef26994d7e3f587e317854d363fd8c10a6830a9418c935aa3270f9c8c9531987ce4a2a35ec6bd041a182291dc7ad24754c1613a920a87f316941fc52ab802e017490a83b2a4fb43f42f683b4a407162490145dd89e213cc20784430f9e11f434f86c10f5217725fbc2090b5a182a5d7c635073d24b63fd818e88cf0c0c06582ca82671d342d0892c81fb03f40998bab0fe62fda099c7f110122f2207ec80510061fac5d740d781fa04cc06b8466a4971b94030524781220d6404751fb8f5a11f2235c441260903fe23580ff017d36de0a884ef0b1e45ec29481711b6d47261a891c786961e4a8ccc405012144ce02c84410785308604d8adf238e44cc6649199195a104c1ea8c21187a321c8e48c4c98432b7c072814d247a30828e4d0e318ea02c403a82ed05d60b8417781cb1846478423d92ff117605748418cb0a3332b7c8079198a26700ec0a99132a38f332491c9199814e3252899c2b9057e44ca769c8d51da5451e1f285ff0cb10af615e82bf072e4aaa873c66f07ed4276028909c99731a6c2f548dd8e321c2c15e82b904a600f492888dd0bc607da56fc0a518b12b761ca803f22d92376129803d11b90e4e1f5839291bb08a48fd40f381e60eea41fc4f5238d0cbe19789248d6721043d786a4844f17548a3422180b211049818221044e491c04746098b561822243d223104e09c41ae90a6830f439c9114089830e00ec92e8971090e43541248edb000a105c41f80890b66328c49a88d525ca3b62245c5b3001e2512243c187007649744b88edb000a0f3c4b890bd1d9e2b7474a40019fde122c0009319126906ee35988da830f25c46e1897103762b7c24389711d56061c4b881bb15be23740ad807c91bb061c3348075000a104c4b881bb15be0f3c1db8ed5009a01ec464801723fe46620c3c005217a25c40dd8e95039619a403a8413009e02dc56f8031079e10ac1c786a700fa054476c8edb1c7a02c441588371176232446e88e908e20ea4226927d09ce16cc2f784931dae46742bb818695bf095c76d41bb800a25c485e81bb15be02e476c4adfa17a25c474a4487a1aa3b3a0ddc3cf1d2a2b742438eab079e2b7420b86cf0cbe0edc03a8ecf21ea056c46291991daa06ec76b4487890e3b3a56ec0e1049e3aaa0e4c4151f0223b4107418789d232ec65c854f0392061c1409341249608b40924adb95b62b7c3548adc890f121c1f58c849eef3ddc1d341cd882e07348e48ca8a6971db432953498f5a1a92972c04f25c931b60b0814509ce31b2927c3210469177e48a85de830b0f342df85f3043606149275347a042018297bc04f08564bda654c41d19514cee7a28241a18a090492753378f32398a2bcc85509de05442bc52919dd202e62f986cb07a2086c2dd81852521001e1e8804f0436001c05c412d883a01d40965333861a087a995c4df1ea521f643e8690922f21c448b528f8cd24a3c90352058812) (q (ReplayFast.packedGroup 6 0xb2c05581dd01022d040c582a11622020c5b64b2d901a4bb422e8b97087210ec3ef8e7503de0bcc5b68b11243a020c5968b92865f0cbc3db4b2d8a6a34ba587ce4102da3c3a583c435082122fe2dc85bb1d2d0cbe39d873d24221cfc399871d0fc242f414380070592165c22e8b89087210ec0d28d251d2a3aac76788cd1db90b2617f832e833b1edc3f08335050e067439d87330e7e2ffc5ce88bf171906763db85970f721e043bb835f0f6e0cd485e92ed08ba117c413843b21e64ac40c5819d171e2e1c58381a50a6e3b5a0cec7e1050e0bfc1648b0f173e2e5419e819d0a6e4532164c2ff0fc20a1c49288c1001222841648beb180614dc59650f38f721c4487e83e90bd522fe17f88bea133191c89b48bf924a22fc16450938d5216b2840c5ad20871a9c847497d8d5a16b63e286f7129e25f2104c2090b5a074a820c1dd1e89408e0ee81fd204540ee2c292eca06f0bc4171822ea06b1b1c360820d0c1540ce1a78380922f313c48b853ca05b0f9c8d35029849e4772812c59924a9405e028812ca00b0e5493f85ce9f7309e48494f8b88364cba7bac74109221c5c8794f47925e253276dcb650ded1e8618992c88f3f1e7c37d87a0862f0c5c9694af18c4e2bc273ac35b24350dbe320921486d707a495842d786de0b5c1b54e13902a1f726bcc72522760e7a676c36722520e7a5b3c7ef0fe62d9a606cbc7181a4d345e2421d842a08747a24ccb9eea401a34cc59b0d312f1e3de8bc69993107499b400187960002652c3952639241e1c78906994710649b44c63882e328a333c6e90ccd255620b8ca4848f106412346ef8dd21bba489c6e92101083e20a820e82c706ac98640af82c602ba1f1c20d07c511ae981846a8ef70ce43bd45e1871e178246ec57d2069236e1258954915f438c46e44678e62119a31bc30d0c6d21ae20c90428d732b7c63145df984233b22acc42f1225075e21e81d68a0b01d4282439180ea0e42225c42f0d710b6e21582da800f112c00280070876156480483e708b515662258005000e10ec2ac8863207515662258005000e10ec2ac8fb901464b4476d455987ae156480b804f08960014003843b217a3d1c10d85df0832437c81645dfa17a3d1c0038f8b0396156480b80b703ce4104124856ba50e45da2acc007089621ac0024185a5ca17cc2ef88da82131e2420840079af2156422580050ad60f9c80480331af201241f0901707da40ec04c8fb9217a3d1c44c9041016e001c0c2841902121b4c816806102ae2f5a44cc43925a115ae6bc8559089632cc0024559812e3b6a275c031000d112e04d8d79014a3b6c0728e75089640248768e130162029c7dc8f8b24a23d1c0e5803121ee40b42718073082a43d40a18449199633247e9806f0aba0f0c80b800f071e013c642882b08e2489a1e1c03f01ca0e54220805908d60f741e083c305ca251407f85a52539121e25b855888971124802828707aa00cc2098ccb1992029404d8edb1af23e2c243855b0ad63d1c45790410cd2112c4648b55075211c47da8fd300de15742b1902d00c2055c293876d1132003c275920e915f32d48bb806f002e15748bd902c8897121c225809b1af2029481944878892401404d8d791f16029476d90251cea01cc209838d090e23244579041084a19a481448af91c232d488c8275088e01bc0ae842309ce497c29f865d0f7a1b1a243c09b1af2029476d8449200a0f540198413199633241d485b3090e410488c885b22ee23fc0ba8fb51e8e094c98b91ca890f409473a8cc9014a3b6c2249005013635e47e9806f09ce108c5aa84711f1601cc14383d508260e343538669115e23b4488845525521b6481d806125e2166c3b68827090e1ef429d8493001e134a81ac4e90a4d40ce76d90251cea01cc209838d20534994455806f09c646dc8165025a04a029476d502581ca026c6bc456b8ad600f4209917b205a25cc2b4814300c2054c0a6837d1c264a2473a456b84a600dc70989731066054c816856b1db5407629a806ea00b3ee40028025014235e27dac5bf0b8240ea7c3c447128e23fc8ac469986f61a620b7c6cf02dd3dde47092a69c1316641f08e089e870e3c9aa4e7187c240922e6c665121a24144469099010646aa113c5cd044d383e1d491d90a2535d633b85ce998f01849789236998b054c4b94c9f87ca18c25acc153245501be5ac8c9f1f6a01bc002925d04ae005c01d803f00fa383c802838d08260f546629037084a331c6ba8f8700ea19a40528ed701ca055c73887d52051331e0378326998b01bc002917720392d666628cc700de327c7da8f77206a001437280610dc240cc367903716b240147a1901d813635d27a1d17704ea11d480e8055055e003c84489450fa2190c3614b5980de00141ea8033217a3d0c85d88d122a63e1c1278b58a2a701bc002837d014a3b5a80ed177128e40727bbd035193e3ed40378005198e331404d80a51aea3b5c85e8f871e860784127903310b640dc7bb900520270f540704f7780de001464f8fb5198a331c85e8f431f0e0784819885b206e1094127866501ca39c420b90f521ee050c81492f9128a16cc3488935208a42641c7815d2106404a650c14d21e9327e03780ad814e0012037c06f015a401404c80a31aea464c76b48598e2e1792056c8591aea10ec05683c708b201bc05185991dad) (ReplayFast.packedGroup 6 0x4b3a0cbc1010076497485e839d07120214939807b21da08e41978bd5032e2cbc19a8b61054e16ac5db84cd03422b920cbc19b032e2fb42668ae4866b0cd42d5c45d25da214a19ac4cd00ce2b92197c1010076497485e8e03000d08e6080803b24ba42f41ce8389010a49cc8768239065e025c6a2432f878e42aa11cc3c700f642ac8d3818b165e06640cd8197176e2fb457282a3054e133c5bd8629010635da080d01b0201057e01c8f7c82030404042803b00f2050c93990d924ba42f4876815e83a71c1438885ea833b00a40e987170e2216bc7f6415fa042218c20f84390876062c030815f033a01bc3e080070d9a2cc460881990fba0d445e1419d833a025c6ac419d800e01bc73b8f49205e35ec20e85cd12d5057e76e818b02be38ec6908eb31d6e05b43668b3082bf062c692826915f62df43668b0e8203021493990ed0202057c3b6886320360fb421c843b08be4b142678061031608e43f98aeb033a2cd211cc18b15ce2cc40cec1a11185057e01d807b05420a8c0af4101807601ec15082a30202057e1f68e792142196c57f85a50cb10406042803b00f60a8c1508b4b01820a1c85e92b1170604040358ba482030c04308864b0c8a2edc5df872f2045021601d927300f6436492e90bd21da1edc81d819d0cf204048108081031646e43db824921fa02140af832f08ba107c21c84350c0e0cd440782a7103208e46048bfa866b2c640418b70865f206c40b832e82bf1edc8dc90fd010a17bc57b85ef0f6e46e487e80850492057c407881b054e206422e841f086a08e44a08aec847302040c58af91e89057e87e808103160a1c58582390c263d140af832f96ea020c58e415f8102062c3db87e10892202c40b845d08be46bc92a84d1083e1ddc5698b130346057c58a423996de020c58b40858fc20cd4124828708920a8c15082391cea021419788172562117420f8435117e16ac5d98619168d22fe040818b1e8a2bbc589432f97822f245c885ab15e508e63f084490d4e10e422e8817101a2f045e48b9116922ed43be83450c5616b2042c08103162b345de8bbb168a2ec458c88170c56057c042845d1e8a10d458941018076497486c91b90cf206743db903b00f649cc85e810105460a8419790fd04722bd445f8acd177a2d145d888170c56117421d8d76917f10e413a826f08ba22fc305881717792bd687e8239050e16ac57a82751aed2bd63db87e1066a112473a8d770876117440b8bc917222bce3548af28b57187c3098b42847346e43db8bc117662d1c40b845d08be10e421d83e31aee18645dd41018cf2067486c803b24ba0cbc01d925d21b246e43db903b24e642f487690fd02022bd445f82391912181a11cc81b101a0abc89b82390b56467a57ad0bd0076497486c87b721da49cc81d810115ea2bde21c86c3101a117245fc43525e611746a2881b102e2ed2080c43b0126426c22e8101103622fc0c64af5a17a436401d925d21fa1edc81d807b24e643b40c58d7715ea010c6a24af595da202c40c881717722dbc58b8bb3174e1ab40cd8d3495db2ffc5da8bfb054e233630f8b5e8cf3067486c803b24ba1edc81d807b24e642f4876844915da43f45848afd0f7249f4384871d0e0e1cfc27d86791602181c4668af515ee35146bb8ad7054e2ecc30d8bb095ef10ec8e2909a95eb1d641518e751621233687e87b70fc20a1c040818b15ea0a8c1508af715ae2c0c78a8eb51dd223347a24af58102062c87e8b2115ea3d1478a8eb51e2e23347744b01872e2c1a57acb2115ea40f257bc2a305422b5c7a28aef82be2bbc58b81dd16012bd63db8b2102be2bdc4078b0b15ea1aac58c4b2195ae0a9c585861b0c4e2ec2585cb1b01062dca57ecb09217a436401d925d15da43f43db903b00f6092493990ed0e221e0458582a310360a9c22e841f087610d40c5860715ae3d146bb8af996262bde7c4815f207a09a457b415f82ca057c7454af795fa2bdc3548af896273c547868e3f1d6a3c5c77a866502da072c586c26921392b5e56b8b0d16ba18545b14b0d8c5e188c5fc4b0b8f02436401d925d0eb22cb2584d0d9007649743db8b0588723fea581cb3b16062ecc5c08b470c5e4102581cad90c6a189c5a14ad99db61d7256bc6350c36189c5ad4ad395b22b4c56b90d312f92bfe93d82ae95e70d143be85ac833b0674576d0d900764974197d0210f6d06760ce875906be436401d925d0f6e0cbc3dc878116210cbe0ce875906be436401d925d0f6e42f4382832f25da117441384390fbe39d445fc2f105c608d4157432f8076497486c85970f6d0b2645f8ea30b7e3baa0ced0d9007649743db927300f643b4060819d065e1ee45a0881725da117421d8b6d018243b401d807b24e60cd486c925d0f6e1f843dc87110eee1e0440b92ed08be117421c843b086a42f487982c903164ac4143844916122bfc58183450eda181c582861321250b260c5828716da2bb4164872f0e6213145904aed85fe0a1c5868b0b16261cbc0d2833f06da230445e88a122960b2c3e281dd0d5a2bb41508af296db06644614b418f020d7c86c803b24ba2cb63db8b118b2e209a461d2e31a49214e21d818a865f0cd43db87090e3a1c1439d87330e7e0cbc5bf8b9910a606942cb8b9690a70bfc1af87b70fc20a1c2248b2d235e2e842c2833f06da230446188a110a6)))) (q (q (ReplayFast.packedGroup 6 0x43d40a68e5b016201cc017801b00de43dc7d984df0286325c64984230aba10541608c8508e2143c24789051212356c84f88d511c2215c0988c4f254e03441a181691f5e04441c7804f089a241c41781ff0efe08f4196883082f7070c00d806f02f63ecc0d380050aba044c75e88cf217e026c6ad80e51cb643b46518dfa8387069c00283d502f63ecc0898ebd009a43b46fd41a782263af42cc853124aa3eba0bdc1131d7a14c47d7817b000a164c92a417b82f6044c75e917b007a3cac9178249002e14c47d78157071a006c037847501ca097472d84e703860014012842308260f540d38f6f1f6e072c1c8866924ce3eea0e1c1131d7a14c47048fae80370a7c002801b02f7026c6ad401b82263af42c1829f02263af49298faf00363eb40bd8fb707d60e4c86a918104b505ee14f81131d7a494c7d7801b1f5a00141e78c99192a0b04308866d2386082c2228cbb02f6494c0e1823722b209dc9b2835b0c1a154c25e861c8387184486881c30c3a43c431441c3863a0c8c0e1429f82263af421b882d02263af414f85311f5d0a7e738829e892f1664002448f882a138c4b4855d249911e6822893518c511ce20e84a2822721dc052800508e601bc21d811308b511ce052800525da02942bf8004875b0b0424743618f320fea160c3e707ba003a14fc8771d7a0f842c34113878e025c0898d5a834f0eb403e8f2b0492086c96f8f6e82270f847d783e71f5a0fb47db843b0a620b0475e8fb302ce37ec01d807b0b5600cc0b38dfb21d2050c2a1847308f249cc72d816109be158420c8429022614fc488829f1edd044e2148c9719261efc3e18f6f053e21cc46b9271077617d42f88497121e20c41b08113034d0a7e1c688cb1e7e0a7c00382591e5521de04b8d5a905b4c647d6453180360f348768dfb0a62438c4168f2b11ae221c465804d1f6645ec9178593002e09246448f6f1f7647749038c3f1ab514c600d80070a6235f40374681849248843404531803616641e6801b21da37ec43b88c911aa32242984877809a42ec9008fb28a630f3421483bb083643b46fd80331f764b947db83ed2042116495284071ab601c429888c9074e013423885271f6514c67dd80610f82197c214852f071e3d0c92f8cd30a62396c7d98bcf02a244b4294482d8b3232247dd92e525de3eda00dc005082621dc04d8d5b004a039487190ed1cb63cac6fd80730162006c7d9847b1176072c7b7401b90ee001404d8d5b01ca396c01290ed1bf602c403990e31e56104c21083cd0066013c1c78c99192a45ec0ab91b70036163c0378f6f09ce072c41688371176235c46988e908e249c41d4865d23ee17bc2d990e490ef4d14002486184920fd2160c861000e18447b782c1007a00fc79582330712096c7d68fb50436093c59c42c190c2001c86c8dfb1ede1994214838f10aa45ec72d8ebd012e42346ad841b05820f9c7d648619ede218412c8f2b10ee09240cb85bf25323eb243bc87711aa4b947dd88698b163222430c3d110d24b94430866f1f7521a64198dfb11ae21a403e922f02a23af40a28e5a90c310a429792e524e23eec2f7843923f611f436085a308c51afe09186be82170df40854853915a16f4455855711921a3428483a48f4307a43d048518e42189c3ae484b8f121f5a33cc38d08321282141c2030505107e0a48fcc820314843db40858b2e4952004c66924b10006042803b00f6092493990d924ba42f4876800700023a547558ed51c7a19940e5841d09c61e64030903b0012040433c841f087210ec21a8edd1a4a3b442f0805104d2212c04546799daa1e642d5cffb00c104060ae88c30876024c841825d1da20e3c214839080034364080803b00f60924939808524ba001c000867920563e1433290bd1e82072c73c901110c6406c20f8439087600248178d7302c22c32080c03b21b249cc042925d000e000433c8101217a43b43cc8061207600240b085612042010c2cb83890b5519e673986791cdd000601d925d000e021403d824924e643644288e6f00861e640308e690f76165c735845d000210e473b48518c22040401d925d000e021403d824924e6436485e90ed00860e243dd88510f32018481d800902c215842cb85ab8b562c8a428d0bd20063e147a090110836072c1e5821b265d173613486b4820300ec92e8007217a17342dc81008b9b00ec92e8007010a436485e85cd073a17046658f410cf31e649a345cd80764974003808521b242f402191df2042332a080c5bb00863cea055c2e705e60e0a042c0ab010a040401d925d217a010c8048f3b0b76401a2d7c5af175a066459445af834a066c58f42c985923ba2055c0ab010a00ec03c814300f6092493990d924ba010c0038f7f1cd2400c33284e3083a46c420e896b0a2601bc2ad92ec866b1c5c38884fa8157040401d925d217a02ac0218388832f00c48b840ab810a00ec03c814300f6092493990d924ba43b40038eab1daa38f47678665083a138c908869508e2399c49d4085a1da42f401d925d0202065c11c839d0712021403d80ab165e0cd45bd80831a4a10ec049433585422d8476c821b1d290cbe0418d2484730e7475082c91e2902ae93990ed0b56040401d925d217a0e741c4808524e6065c14390ed089203042bf818b010210ec055885110c2116c26584b3099a30145f38ae5061e) (ReplayFast.packedGroup 6 0x125627380b10a090b160ca83cf082e1084143855d09be143c56689050dca235403083bb06fa166c3a7849517462e1453582d70566334c46086610cc6199438082c51bd52bae210838f0a9643dc8768d7321ea340c6a6814d1a2e013c0964ae781362b9632f86cf082e10842248287008e0e3c87a90d5001e092497589450b66318c49a855711e62b940a68ae7079e11547e9806f0aba497c7374ae79ae611e623c8d1695cb1124044854b814a34921d7c471075d11a6234854b09f52b7618c8203045d2b5e923827c808b0f9c0224ad3a48e0632566c415232211524bfc5f304c24a3a4b5c1eb0ca525a60ad90f49267000464290f508be147c0ad4427886a106c8e68933049217bc213807a9293013c05b494187d20eca0b5c6e102d64312469c0711ef1230e891923090bf0c743ba435986b24c6a395c72b058d120623080cb0901153e233885f066514e6279854e86931ccc34d91b90f6e1db42f142d18a720d2416892c3120225fa457c7392565041608290469147248c4514835a40a15ea31ec84b225a1a82316c7950ab61f0a314c37d240510b615f804719590ed61e6927085df01d4334842b11d10afe17782bf10ed0bbe177859925de325415f80470e321c2c85e85e908ba001c195c25723390bbe15f8047192a1c6438582ed05d60b84177842d06560ed45a890bd04ae17a48ce43b5865610ec21683b5012e30ba1dac32b087610b415f8047192a1c6438582ed05c242f42f48235076a025c618432ba5361c6421682ed08b60f843058047192a1c2c170862918d242f422e85e9046a0caa314c71905da0f8430583c7008e325438582e1000242f422e90df0bd208d426581c319e633c40b38c42830b1b4c0c2442d87da42ac15f8c9505da0bac17082ef10c610b417582ed05c242c412b82ad20420e0a216cc31012e2d421dac71905da095c3dd919d0c16117422d832b8996070a15fcc95115e0004019841b008e42f4195862d085a0ea4468883505da0b8411a87190e1619ec2f582b90f76182c1da82bf03862b5c26584c509a2117421c862904821b2c7f78c7d0c7a2e2a314c2b9188a31fc10d8b3f16ae032c56842bf915e325417690bd05c20cac11a80470c5a1c64385867b0bd600040198c43057e33d421c889908ba437c634857f19e2059c67942bf8f7633a420d83a911920bac17782bb057e197c314903b0b2e33cc22e8907080e10ec6288141245205340c846298e160b8415c877519ee1b346538b8b17fe446c5ae43b5a1420ed49318bd10c5233dc3668cf4885b0f1c1eb83cd1bd2116c674840916010cae4578e7906560f1c85583cd184e4bbc04b8c60865722bc64a8e79217a000417582ef05760afc46192ef07da469c22f8de90322162c0a0842d012e3054615832b182d10b66308c53186e306c62a8c47085a3192461d0c3115f00146438c95115e31d464a8adf115e230c3328033083617040e583d5201a221499786e504ba084497882ae9187093c63a45e5849e404a1dac70b05c2234a0b7c5ef02dd011e0238c94857b17cc947405f87ce42aa023c04705d60bbc15d82bf007e2b7415e80052472000485e8079076a017c28f859907ce469c0ad845b1bd210ec0c8814080bf0bb4177845d0876017a1dac7190e160ed41d883e90bc9210e1f3845e857b4bcc0024047808e0af44214047807e22bc461839522da011c56f80e522f643b44a48c87128231324a4c2ed05d60b8417791e0928331d4210838f184204b461e48c3876e230a49dc43b25a1243e5e3935f1795234e9318774919b06c404742bd807e0af465848c385da0bbc02f8adc917f1f042b38b2a9177029c00d48ad9182257c3b1488783aa096a43bcc21000918b6701862d19b921ce2ae85bc885b0e3c21690169087026c61148319852097c646412b82562cf2416c6c50fb11f0e7a5845c8f271e4c43a47bf97b60e22374cc39071117d61ca86a10bd508f65a6823c8947076c7a2434385f22522094c34302510376251831501ba0bc41bf811f09460c5406e82f106fe06cc2fa45f78d5a24fa105c7ed0bed037610580dd21b217d20ffc30d216904c631a92da81bb128c06e83850366047c2fa40dd857207fc17a916f0dd204c406e461d800a0f3c7ff40dd81ba187403c477f804a02a2374c315057207fc17a916f0249187606c815a81531874054809d01423bf2054cd9b015234c2098c20b026118767648d67013e3f722fbc75b107240c2098c13103fe0d3c65f81388beb489495045f18132029c6cc40ad815a006a2edc06100de158c00241ff862a128c1bf81ff108516ae13d91f904f9154e1e2865507dd14c61a7818c894714c4251453f925e17da298c0d9217a4a82251c97321d24a82247c1fb1fa90e4e0fd9333061a1c8c88f432d813635b2169c45100090b4629c92328583001c9258004853f1d443a9881e84ef477c003423da0ca41241e7905084170c540d980d9024907fe381811f05a505a62d981690c5e189c4f8416993e62af43158aac82630c541a5816902620b420e1cad718122ffc4668bfa82d30d2c18a816906fe25cc098915a82d3047c0b441a780ae45ca0bdc7870bb505a618a834b05a604c638283308227044c7e586cf1f81044e37486d120a9044620b93108037006c00281131d7a05ec7d680d187ce32ca00dc1131d7a05ec7d690ed1bf6)) (q (ReplayFast.packedGroup 6 0x1caa5d9c0cb1bb92ec61ca83971f9617cc7df4ba78e6a17a25d2c3ef13c52e8e1cb839b0c0e0e5466b8cdf19ca17cc3698ab483e33e3c0f84ba1956e1fac55d423b84761ac47ca4b5d96ba2e7e55e8ab50c47188c4f84b9da0ba3e4c1348d869733103435082a316e121061cd83950732461c2f48840972f103489a87750e6a1a725cac2e10e161dd25c9c40d073610143358781224d2e461dc9048971b102c26484cf0a492e2e206840b063a47241c14b7196e22b0455e87fb14b92e260118405054602425c3cb8515462a943fb8aa0970b2e145608803158d2e163fe87f915792e0e5368a790ffa29d25c0cb75158a1fbc55e4b7f945e1fd451d4a07940e28043f58a0296eb2dd43f9880515912df63f58a228fd31fa43f987ff15951fa656287e915812dee036899e96eb29943f58a5e96e701b44d14b7196e2298c3fb8a5e96e320143ff8ac696df20145514b6d96da1fdc3ff89b5036e297a5b6c9b7158e06dc4028a6296c732943c085d295f70c6457d448788161014243855496bb18441cd839516c627b4315863515522d7455b4b6387360e5430d861f0c2627cc5ae89ea96c3186c30f89f296bf18d44f64b5d8e6a14525adc067099a267a5abc2050c1d2d4639f81f4969b007492e838496972aac4f586351559211e20685d9108d2d2685e85ea864b048c1924b458e461d6a5a1c65f1c0640325a0c73b0bc52cfe1279312967b1b9436c8ff884ab09543504b3b8b3a018a59ac0511dbd2cc620c84df0abe49ba597c4231ef51c4e2118712965b10649374b2b91a643c43604b298aba0b12590c41917c221aa58ec81910bd2c666108cea96273f2c12f8d8a96230bc430585a2961f4ac407345158bd209542f140f7883a32144a284710b6603dc28a4b0da29e4ad21acc31f06b12c2e3c0873310161eca4bec347052225f2584c52300152c1e18288508f3b032c3ce4ae5861621448948ae496071e1c3dc4b01a486237a57fc64125192bf61a7834d01252bee1a682a5070d2b761528adc95f3066c0418d2a91470b1c45185c485331ffc14c836695ef03c419942d7833e0b5a57ac69b23c92bce29185ec822310940884aef873e40e430881d504612bb618c82a707012bae0d991a895cf0c64153837e95cb0cec1b34a6b86220dfa50fc34d05460dfa4b8c30b06da44a442849578d5640fc7a386f69287114c002479d86061e7208ac89522460452499c3110701234e360820d0d8d23165fb860b073600aa37ec66f0d81171e2e386fd0b95097e12f82631f2922d697f8e3690a7101c22c435984060d623d1cbef17e21fec5d4479b9286433a0ddc7c1085e17cc0dd92e48e031d5c3aa83be8cc70b9c171819084171c8c299820a8cc303e41ae90948a87007492e424d87960932250c3051af112161e68a50889b1e8c3d488748787132c52843b1803a01ea1d6c4df0f3247c21d3d03723110d563c1918285ab0bc41718236858b1064350869f0f2a16cc707424d8cca09343cd42b783f60a2c999426784021ac44ab40d981b24a82132c34f0321033e1e980ce824f11ec1c6850f120a242445590dd0cba287c43540af89be234a01ac38d082a214a004c127000a099474a80091e760f5401a80ae8013099474a90ed00123cf4093800518ee31d41e180ae84cb049c4b84009824e00141db83cf00123cec1328d3b075a00d60938005006a3d0463a90ed1fa603946ed806f056e3912132c327024f00046ed80351e8200bc09380072472095c79d807d083211ec1328143074e232446a82670589049e09382c5a53601ba093c0011bb600d47a081271e7611ec017826524d6232446a838d083a137c133816702923a5472280e51e4234ec33288d284cf137c1328bdf0a86156c2af8e9524aa018479e896d204210a49388f490be63d12132c3cd07ae3cf473c8f44824f00d47a0841d21aa43d481683e70492050c03789452142498c2d98f4900c21b342264035806a3a5487b900f024e3cec00380051c023d2493b8f3d048209169778f4483cb0544277885500320d548f74035806a025c69d4127806a02be04d8d3a806b3c8486c80751bb600bc8eb8005006a3a5487b917b245e403c0ab80e5236e3cec00b8249000e3914037838d08260f548bb86650846139c79f88df1e9223b486e86cf08aa49ac2ad91b2806b475c4b84009a4a200fc92e803f071e001c162800525320f9c1d890a1205a43d4238806f02860b541f3926300c240b4037842921ea050c4a285b3007e01ec12490a100864a6406890ab1266049c01a841d1daa40bc7c28d73039601440b28008806b00d4226926300c21b341b08f8d2686241201accbd1982383476a902f1f0a197c01a86910d9a498c0304035839601d401a8429071e24d449c90c709ca21e40579207048a382c0f2826704ca454418088b4889b1e6407b836085ab3d047908f49083a1284482924501a23a52162c007058a0b541d6c0a51d290b5620b8421071e43dc8768f4121ea376c790814d00ea199472284e311d221c4627815d013634ec88c8ae51e910b1600382c501362baa162cae7082e11241438047075a003c87a92eb128a32140a1874108e2121416a82c502b6231403786610aba137c287890511aa11342f780a518ba3b74223918523d919860528ed4858b00c4027841708420e3c0728fd300de0b147068e6f1f0a) (q (ReplayFast.packedGroup 6 0x1a2c560423b82d22d2a04ac39b072e0b9418c860b173d002e1d1823b00160dac2a1849719122d3404a85c6892f002c24b823b072a029c828476b85ca182a2e3c899072a2f6482843a38016125c11d8395074602646c343a3804646641b58543069a1dac13e42fd85fa0e8c55387e315490e8e3f687f915950bf65638ac90fce2a8a04ac023080a2332005c36b0a8619ec2068395080a002c34e8095063a192c17e82eb17964a2c1c342fd881a002c34e85d5012a0dac3a8854310ea0a2e18e840d08164ab48e38380812b002c1b5854300c225d45c3400b803a01ec1b580950422150c030840d07360e5420283970d361dac005831d255a4d6c5cb86c70c1e097c32b8a1b1446132c3f88a148017150c1b5876b012a084434d885d047619ec030840d073610141cb86550016183c1d1834d26b624cc17082fd063619ac508828b15662aac147c7eb15590a2e1ca839903ba1cbc2e3892911ca20f44ae82cb01820a2c147873d0921284651a8a370fd628ea147ca87150a1fac545428b81961d844d0400b812a084434d885d06d6125c2a1840d07360e5400e8405004e0e5c1a88781212224cc1c0828f05c20c6c335800b01ce28441458aab146a267c5b98a849423007401380e7072a285c504898b14222dce0ee8bb28bb31764036899086d7125c1b5933501292d860ee8f3a9627019c4c849f993f207640ed8a309507295c1dc84b514a9125e1ca849692eb0e14329c01d036e01e22ecca510c962dc229ccb710c9629d224bc5431f59115e5b98a7886d702542a18395052e3eb2147c029003a17640fa40958a8619ec0308395080a2d8424b8bcf012a1d44399828f098212c42628457179621d43c0853906d6170e2e189e886d70e5420286470dfa402c7d6806f0db61f04562428f86d62efc14789e50ca2191c5428a67150620241dc8a81096a29f21b5c7330ea20ae443a878106d627dc3f989f086d70dac4ba428f8ea22efc3998395080a0a3c3288647195a21d43c086fd20163eb436d8ac514ea2ad43fa83b9154212d4549428f803a009c4ee85c313d2133c4c480e701960a3a2e1c80913e10a3e1ca8e06812b2f3c24b828f16c208ec33d8061081a0e6c1cb8b13012a42441ad869f0caa194c23187a10a5e170c1858807100a2a8484b8547139e2a4c07a88a7124312fc54245c38a5e2ab455e8ab7146e20242d0872f1546170c84b85471242274454a9101097e48cc5434095979e02545c0806096272f3c04a80611702125c5b0828f0cf60e541cc875306b61e042318b1322792f3e24b809516c2150c030840d072a0e644f08bcf12ea27ec5e887530f021a7c2ec913d18f2326c1258c8a97a32dd452e4bcf812a27845b08061072a10141cb8a5d179e2dd453286510c8e1fc452886fd14b6295c35484b5209a0ee452a4bcf812a125c4f087a1144e1a6c52c872f051e2d8411d867b07360e541cb875321220d6c3c08a5b08c616842e188e512ba225452f873310ea2c4e80d8bca892f02545b080611626125c5b84bbf872a0e5c7ff4b13812a01844f089f50ffe27c2140c35d0501125e206864d0d39097e589849704be09a47b844979a9e09846ae428f812a150c1ca8fad051e29741488a0c851f01841ca83631d9e0a3c1468a1a851f018440486f1051e125c50a4b63941a0a7450d48fb881a101436286430d39025604a831916c2150c47d838092eb1034326869e91f7211c2a1831911f502564ba89f7177e150c1ca8023080a27c45b1834d069e0e8c4ed80950d5a2c4a5e5cc2119b125d65df854312e92efe5df854300c20b8c18e89f3070a27c43f5880313ee27a45e1c58308c52efe2a1806113ea27c43fb87e513e64ab44fb4841977a21044fa4bbd93e20c6452e4b97804646625c9c23d14a12d8611d8395200d2d7e1ad860290831fdc4f9476b85ca436a2e9c39b072e296c89b89e0847708ec308854300c210341cd8395080a0e5c5b088410dda1b4c64d8fcb0ba62e5c172831d0ed6182c43a86c114b61e043ff8ab88ba70e542a1806110821bb464d861116c208ec1cd839716be2dc45ba8b93177244dc0b485d314b12ee655b862715512d7e3088543072a018442086ed0da63f2c5d8823b07360e5c5b182e50632182c5af8ab6976310341cd8405072e2c425b1c54307012106308823b0a860e6c1cb8ab5226e182c17282f1172e05a42e9838114b91896033899e847718944208b6300c2189442086230bde150c206840504761bb430d8bb114be168c8d24ba383d608c211dc0610c222d8431288410c4617bc2a18aab157a297418c8ba304762ede1768236974701842068395080a1a8456081eb0fc645741188ac505e2080c4164b61881a101431c8ba284771a6c500873b081a0e54202839710ea2e4c9a0878716562b1450d823b1491188e5b08623157921063088b97176e0c7452e861f13c11896308806117721d444a98b95172e2edc3b588411776189430f87ff13d61a6c4fa462597762aac4f8869b0c4a2b0453a880109962a825ddc6130c3227c25dcc5d316c718543098abc8ba70d7c2a180610ba62d8a5dbc321172d2d8e308839507322af45b88aad0dda2dd434d8c9b193a2d8a2e9c35f0c2219ec030839507321d6440288070fde2dc45558aa1158a1a6c3a98781194a174c1758c2119b215fc3ed4bb58ea61e0443a472b85fe) (ReplayFast.packedGroup 6 0x17463a28490819b28bc0668a80892f0c5c24b45c380da27d22a1c7f90ffe20045504481a2ee062a13bc5fd23b506a62058027027e150c09d41158286171a005c11500c2171c0d4827700162dc4290848100c204542e381a904ee002c5b88521100e201455044818c8e2a8a23fcb7100c107c61cd83950ba1002e13b81a90b8e002c03081f10a422c2c18bc7b310121fcc55341f188fe176413b81a90b8e0454005806107360e54014801d062e07c40fa84810e6a1ffc2f18b8d0e5d0c5e0d4840b062d11fe0d4840b0422170c23f83178e7222bc18b933888ff018413b82110b863e3c2ec81d5035213f42e381f109021ffc400847e8e5f14e44cf872b80da27c223fca3515422aac397872b0a3e12d44528a85152623dc230847e83e300a400e81f103ed17662ec92b10bb209dc0d485c70016018439b85210e7e44842fe45d9822a01842ec8b710bb209dc0d485c700c21484375c64716de2a82323c809100e2af22fec5fd154e1fbc55145fd900e1fd456445d98bfa17642e1c00b1616171c0d4852104ee01842068395080a170c3d9910d0c8e218c36086ea8f672b143fa8aa08bb317f42e381a90a42176413b800b00c20e545858b6116fd17f62ec85fd14721cbc13b82ff035213f42e387b30a3e2a2425a8a9708c211fc47c883d171a450c4d147b38ff201822fec5d90e4e09dc03088010ffe06a427e85c7146a2a8425a851f15262a14230847f11f220f42fe84cf133d176613b81a90b8e0454005806107462dc42b78aaf0ffe2aaa1d1c39b072a14841d188d91536201c55643a38ade2a6c3fa8b0b156509de08a800b00c20e6c1ca8277074617ac2b7873b16e10e8e08a83a314b1172e6b6809d1d9d0e8e13b81a90b8e04540058061072a0e5c52e85cb14c62dc4342904b1eaa0e8c4f081dd2562289a1d1c11500c229743fe8a5700160e5420287e309964a041d145cb8a42176452b42778f66045413b8a5914c61c9c0ea81a909fa171c0308a5d16e21ff43428a57096a147c52a8a5308c2239430885cb124e23dc23f48e5801601841ca858b07451ece0d485c7022a002c030852114ae29742ecc7f1100629945858a5e84ef06a42e381150016018413b85210e761ecc52b8781092f29943f88a5c84ef0454005806107360e545b88f8f0e6a2e344f085d90bc506a60d4811504ee125c53147e38c8e194452e8a5b14a21ff454141a9835209de1ca800b04ed06a624b81a90e6d1d9e1cd839503b2076c51c8aaf0e8617aa39bc061022a2dc225ec0971d7d064607c8549032106a62e3849707621204958848100c20e5400e8027072e28e40d484bd2292191c3288ac1157229e44048aa5099e130425a89a3161e2a2454b80cb0772386225ec00b0ade2abc1ca801d004e1cdc54484bd13461f8c58780cb1c3e16ec3b38e1c897b0e6c1ca83970ece134425e913714f22a5c55c8617172106a651c800b0ade2abc1ca89f503ba3d44472806108160e5420284cf154a12f42af856d1ea63a5c0d4855091cb1f8c26284568fc7268c1ca801d004e2a245878bb28adf0e6c1ca856e8903002c030839b072a12047c7873513ea178c3258ac110122a9426784568903075455788e514721cbc3f18aa509822a2426789a308ce229447b84b509022a5a3f1c7e300c1239603081e9252a27d430087f9954a1f8e4048ac08c03132c22b456f8e6a17aa24bc00b0f6d0cbe0cc832e82ab263c03389de822b15bc329811482432af456287e3158104563fc81150242002c03083950f6e09dc5608aa50fe22b2a08ac4050ade171c22e81b30356065424b8611001601845c387b702aa148c895863f0c022a8c5178999139204545404601872a200c51b89a10c022a1a31fc9cf133e2af45428a35022b03bc18280cb02290486202856f0b8e11740d5800b00c2102c1ca8b0b02421bac9a88ac10aa209dc2588524824315bc9568287085a002c585831d06a210142e3845d036606ac24b840b072a007401381212562041c258852501ce09dc5608a39154a268c544860188a6032c70d41078ea6102c0148023080a009c2a8810722120bec844860082434ab40058b0b0ade125c2068395005200742028027045225d413b8121115e23940fa82a30c7d25d6202845d158224ce4a18aa490ab019c4f8463f8c7e1b123fcc56f003a45ea2b7c01d00f61fe41c282a314362e241ca856f063a4ad44e780831ad915be1c287f90ade2b0415389f100c22af43f18ac506a2478c312456f80161edc3fc83850546286c5c48061003a101403c885502022c34550845d139e00142b7832e925300a400e873b16a11fe624b840510c61fe2472c229230d1fe603087f90dca0012466c06713451fe600580068ed71034202834d24251bae37586e50d9a4152375d0530db24182371c35107051a2e34289fe8b8f007403c45438a92443a17ec38500c2007403c917b228a1edc17e449780c2002c1ca854307461a2c00e85c720b61b3482e8899092e1b4e151807a8b8f018400583950a860e8c34580230dbe1b4c830917711324a4a2a1c68b07620a8c50d8b89054e0e6c1ca83970b8e125c3038b9d0a862ad2345c00b072a1b8c1c285c780160e5400e917b0f6e09dc56045439776188c555873510bd125e206839b080a0e5c5d886c50ed60e0a1d1c3a30dbe1b9482843a3a0b61bac829436b9556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a821a0caab0c3e2aa2106c39b072a2e9a0edc12900da10341cd8395003a10141cb860b0c0e083436382af102608ec0d4d25d071105a6206839b080a0e5c30c862b02d22ad43058607041a1b1c40982ae825304a456389f50c021344466412993ea0a1c2068023080a076c09487e1035202445108ac1055e0aac31a837906fa031451c8baf12c6253c035806714f2268c1a086410d8a2ae435586f708af026c0528d3486830e54202839707de133422e41a982521d640d482a3105227d4033806b1346133453c41a993ea2b0431a81290fc2076c143840d07360e5450286a1094606a42fa83890e3a0d020d4c129056227d420686a1140a128c56086350fc2076c3ac8287230e07c40d4881f08ae2a243918341a5b6258c035888114f24ccc32081fd157106a6560881515c224ca094c1db13ea0c343ac828707360e64011839700c2002c0788121057e298c565875306a20d041519091170e2b045cc8a05157218d40fe84a3266621fc44188b312ce14548c387430f4e1c6c88189b703521ddc526812913aa06c42a48481215d1456206839b0bea1c743b044a383aa1d9a1a0ca2102422b2c28f878d149a0d0415a80f114c60d443ec87050fba27d40fd806103b60c343a48759050e0e6c1ca8b8715820aac85785470a2a275454b808301ea224c355806b1572190453c41db93ea0c343ac8aaf0c5e076c03080f10a3e04845318acb06a21f742978b87215e151c4ea8a9701ea019c45389a309862a220edc9f503b628840fd8aaf0c5e0a1c3f092dd12c6220499981d503ba019c51c89a301b2171a0edc9f5155e18bc3ac828707360e5c25187e125ba258c4a781db03f207f455c860f21221a9c56088210dea0a8c3438a0483b72abc4fa87590c5e128c3f092dd12c62204143839b072a008c20283972666076c0358a0514f20a8c4108829212212cc2cb855289472abc4fa839b005200741cb80f10242298c56582a32122195450281f3094514e61a88538892f156c24b46618de22cf218fc31f0cc10eb620e83ac856f18d415b42ef871e0bba1b0c41d06c121063f98c128203206c080483d86a2384a400c73316391fe61a8935c8fd30afc64d406d8f2a01b23eac40725a11aee20c87d483af1aec0eb47e788322f7a3f2d1fd12791c363a8870c89cb10bc27247e3883a226a3d9c38f21fd1e4e0dc91e28a3f01b44fa851f01e2298c0908acb06a2171c0db91e311991b8e0d889d48a3f01b40788a63158201842068aa5170a147c15282a30d422b8422986e30e6a1804325885e8c0318044fa46e3940a27d4014801d155e07cc34381db1ec1147e030806d154a2e1420684050d8a194c1cb91110d3a2b04570851e8ca70e6c1cb90988a3f01b4229839722222abc4fa862b0a3e1914300c06b14f1147e0058029003a254c83981f51c0501b6030851f00da2e1a2e8c6011341041e4f4806713310326012827a812b0774559406d80c2048428f85d1020e03241a883830ca601b4030851f0fee041c18d8311012a267c51a889512ba227c3ce8920812b184404a4653820e0184090851f0ba20d4406480f10ca6147c036810707620a9c37189f28e9b008c202831b216d1b8e03384cd1341194e1c3831906360d7c420406d8a3e041c064812101e201842e883510ca629dc371838706320c6c03688408dc7147c3298107003a1b8c4f98745854e01ea371c6530a3e01ac53b4653820e032403081210a3e17441a880f10fee29d41c1831b16f62ef22e8cac90fee2b12036c06d1341170e033806b1325147e28f84c1020e0c743a880c90242002c5c5838305d60d4443a87350a57132c39c451f820e0c74064812100c21b8c3a6447f82da38f2083c10708fd142e1ca839901be147c2e8410781e2002c0308a5d0ffa295c26084cf0996294c4c88a51074229647c7850a819303c403081070192295c3fe8a5c8a1701b44f040c981e2041c2e180c9036a2644265848580d22942064c10701e2170c2608a530016102c4d6852b0a16133c4d68a53003a009c1cb899101c6032471184cb0909041e329812108160e642028397020e0bcc1a8834f154e275c2aa84ad203a2a62083c1070b860c741c041078b860c74090800b00c2102c1ca8405072e0a1c1b882bf0e9a171c0d981ab15c21d145c183ef0972041a3a6cac50ffa2a9a3a2c3d50009041e2a8810726a1170e03085c316e11cde0f4822e8e5713f42484729934a019c4fb464790aa267a300c06713e5170e0308653170d0d7e03389a0824301843de835f077204822a1c1611cb114e6206840b05ea0d2c3c94457897e130c22b43b98fd61f94563435f80c20d7c26083b90a72002c26584cf14f2268c1d08aaf1f1e170a29cc0610fca0d7c25ac4c10016132c2678a75133e17647c7872a87732a243f28a8486bf0d7c3f287e715410d7e56087f1154903c61af806116e203c403083b91f1e27d42a184cf0c010ee6078800b00c22abc2a184cb14f20e842608a8881e301842a18647098203c403087ff00160b7e2ec873681e301843ff835f07360e641cb8f8f0e6a444426787e9150a27c44cf8ab5096a440c39483070e9a07f45498a4908c203c415a833911520b7c44e89012286127451a83b90a72254a39cca7b15660e845454737899629d2397c9a500d229ea323c06106be2dc22fec3a11535176655583a11509) (ReplayFast.packedGroup 6 0x28845608291080a02ec2068061070e045456386531f1e1b1455c869d0fba19843558d7d1fc104560308ac10eb22e1c08a8b6c8c030c148cb92308be300740b180788b3b0e641cb8103095904fe20580270282058c09f456f959214cc55145498c2a24b228fc01d15d601e2284c6b1127d120624081a10346295a240c991034a26621bccae706d7008c202834f069a491c4eb8af914450b4656b827e845b0244923860284533f042e08fde844b14242f841f195ae0242090caaf14b22ab44968a3081e303c40368a6281b301b40908aca817702ec1cd839701b2184489b81f1044a0b4430882d3045a186c53b8229158d0b4e202839705a50b4611281f1072e0e6c05d80d90c2244dc202820d05a20b4e1e3845b20c90b46308822d0c2629bc1148aae845b2ae45388229825201b2112c397073602ec06c8611226e2b0455a806d045a2af41068aab0c2e08a2106c40d07360e54106873503d60892116cac100da0e5c1cd80bb01b2184489b8ab50c4208a60948a7483e3002c1cb839b017603643089137081a0e54202812908b608f453a8a710c36184c53b8a6f03e21cd415082258d42178a0f8ca7114ea101422d840d072a008c04886c5141e1aac168905482530e541cb848081b302ec143840d0046101409481f10452089411681d3054e0a84048837901b20b4c56087270a3e1b14329836a8a3f0a1c05d812903e208a4112822d03a60a9c1508405004602441bc80d905a62b04393800b07360e5c307934b158219441b542d380161f842068395080a1a145318a2105a61b1455c89570d560b4604d8d8a81b3002c3f0840d0d3a10145578aab14b2285c28f86a70d8a194c32480d9155a0b44537451f9556002c1cd8395080a0e5c3078aa90d56362c04d809720aa466c7764379880a008c05d8129045a074c1508091054e07c41128229050e0de428f436b80da1f8452e8a1b157a0cec1b5451f881a10145608aaf14c628842e080f105a61f843628ab912ae1aac04d8d4886f304a411681d303e202ec11482a705420a1c1bc84b78b8200221bcc06d0fc2103434e8a59142e0cec3b68aad01b20dae1858f8285a703c43f0839b072e194c3078649158e1a9c53c872105a30c2c152c45115b108b620681290d3a001a0f8c40d02521a740038405081a0e5c1cd80bb226e0ec415086c500460244094839503e22aac50d90bd1c062e720f8c405081a0e5c1cd80bb226e0ec415086c5025207c45548a170d5640f20f8c397073602ec89b83950d0a2ae451086ab20ba42f470141d383a628143458a0083a70dac3448687155d06a62ce8ae0825302ec206839b072a10141cb81290fc203c4036812114c62b2c15382a506a21a840d491370bc61b1438287d8835310341ca84050452190c0e9882c825304a4030840d07360e5411681a90d420e242f181f103aa1d9451a896f157908b609480bb050e0074116864d05a22af450d807b054e031452e8a35067605a61858cec8253018405d839b072a0074011840502520d041bc82290c9a190c327816905a2024492e807b0bd61c7416984511dfe025c6ce4379803a01ec0d4c0bb072a00740f581a885a729dc5388287054e0a845288a0f06161aac3ae8b650de904a6030812905a3007405d8155854201ea094c3410cf602ec00e81550c9e01ec09482d3141d05a61be923682ab0e5485e83888253101401180910cf602ec206840b07360e5400e802703d60a9c1c485eb03a615bc41092371052190c32788630e8616342c086c5242e07bc03c814102b603040948a63065e2752094c2d3096d02ee202812902d2147c0aa886305a202ec033899f1286266206cc39b072a1c74393871f0bd62ab205dc28702d210144318155025201b43b6851f05a2207c1be83790c22102c00e839700d642f492e8079239e03642a480bb0182003c25b40bb824a056c07c80ba8a931db4205839523424c9c24486e9189512de03687e114ee128451442d1850e10b4036837d0fc220542c08601099a12dc26191fd0e9a15240358a7b14d2299c16889c28c0301b440a876d00ce180230cc40d003a101436986c68c0300744cf89a1134a18dc4ad914b22821b4c4c545859316423c4cd454981f209922a3c6ab15750a660ea867b0bd50556094806d02d20abc28f839b072e151c4148821212219645ad854702d204a4036839707360abc41090910cb220a428f84cd239e019c4c889a1060e18dc4b3911702aa0ce414c4547825201b43b681688a3f04a403681690a3e15242a388288a9304a40b4851f13c201b44f886110fc20a1c20285490892116c2c2860113e6208438f830b0eba2b644b386a7222e485c4ef833906cd1806308806d0fc2204432289f713da1de419f90928a9304a403681690a3e0abc143839b072e151c4109091001e19622a3c76d00d9147e03689f10c221f8400e8547103a20544f989f70e3e01ec28f82a31312276c187914110721d722a3c9f115c2250c4f4451f80da1f8400e90bd00f201ec06c82a313ba276c1cf883922811456342907682d305a4094806d09470d040edc395072e08f45d24169803a49740ed81d5025205a40368341072a07541c48397047a0fbc5378a750d0a07748398a29014a170c78a831521da0b3a240c3ef0683165c57041dba17a3d140b4c12900da05a4206839503b60d041c4820d16ba)) (q (ReplayFast.packedGroup 6 0x193c328869d155e2b1c39085150fc20b645318815154a114c7ef822915b2074c798830504450b66185885112b624ac48582d912e206840cc89a306b2275228ac35b00c22e1c25981b08a130e5c1cd80a121222ae41ad84a701760e543f48405081a083431c8ac1040614240788afb0632456413d4509872a1fa4353839b07321f843e4871b0e3a1d94563861b0eb63f1c7ee896308a6253c55286f50b3619ec3bf44a781760e543f48405081a083431c80a104062b8422d83b90b4612cc1a081b087730e6c1cb86168363080c011802701e22bec18c81b9036244121c5c02502263f22106c0bb01420e6c1cb908f15722b0410686a916be2b2a106c0a107360e5c8478ab9158202ec202820d022a2b1c30d838b1fee193c22d8a7908a23f821c5c20d1582028414a829d140a298c0f58adc841b2b0405082030176083414e935914c5088e0f48a38841b02841cd8397211e2ae45608aaf0c26103434e820301760e547ec8fcb1ff23fdc0e985c1262a3ce452681e914720f3453c8651158e08348d18aca841b0ee41a2877d11720e7a050c0bb081a101405086c70c6e03643f0820d022a088c5608a2115722abc56582910d5a184c4ab8ff708a2194453c4223881a083408a869d080a028436386370176088c146838b158a2aec511853915650e2e0508405081a1b1c31b820d022a088c146869d01b21f8405d83950ef20e2c2538ab51556080435885090b423f2c7fc897b0b7214fa253c0bb080a103405086c70c6e083408a869d04460a341c580d90d5a3fe434284a706823f82253c45112261944537438b9436286450b86a9094d088e206869d01b210143638023012202ec40e8ae104460e2c50d8a151432285c35484530a290e2e57084050046024405d8661156a1ac43444223880a10343638ac5154e1964511420d81420364202840d0d8e18dc01180910176208440f820d0d3a088c1c58ac51576288c55982910a731aac253438b8fc2101401180910716286c50c8a170b361aa43428db11ff2027478d438b8ef20e2c55a8aa905221ab4253c6851ff10e2e10086b10a1225ec497838b157a242c555438b8a1225ec49786b1052240fc6b58aad0106186c4e5897d0362027c766422381b21f84202840d0d8e2b045108ab9155e2b2c14886a90c26255c6b5809f01061b8c766420d880a103405086c70c6e008c04880bb103e088c5608a211572083456342238142207c3f08405081a1b1c31b8023012202ec11182eb05e20cdc29c834f0e860e2c2538ac51576083456444a78c6e129c55a89cd05221ab42b2c0831ad5129e3bc83190a1225e44bd889f12be129c55e8aef1469129e148801a8717286c5118a1d14322824354863b0c3620e41cf42238632166c1bf420d85221014355861b1fee35ac327808308b63f84228809f138606c476641158c9a0832050c0a106a203c408a88110ab61f4c3e887e106ae009c205835d02820cdc2028023012202ec14684a70716283450d8a21143a088c4de8a0b033225c43bd8a170c9e244a1c5c397118e18dc013840b02820e541c5825f082615940418d651ad6352c6af8d1500ea19a41e4816109ce16f435586cf1572296c55b877b148d159631b80f10fc227044e789cd13a2114430d86ab13862b947fb864f1395129e1468405004602441a0831f9cbe3f846b08fdb02da18ac4de41158ea60284175839b07320d4407887cd21461c6a050c753017610341cd8405072e045403687e10c5e20544098ae101421a9c36287c90f9e081430586110c92190c47d844f063e129c1488a1d142e1a145788b650de5129e03687e107360e541cc87e90dee3f7c38d894d0d0a1c744af875b15590c7e102839b072e182c324844f15c210140118091143629d42b28083139e167404189cf040a0e6c1cb860b0c92113c5708395094e0c7c26c4565872a0e5c6c783cd1b01129e41887e8889f129c550844f14e9129e228845314d9088e50d8451141d028608a806d0c5e205411184a70142286c2298a14814318dc57084050046024405d801d0cc22a8434480a10aca027c0418269139e4a8c7544565803a35942ae85651ac645ec69240a181421b4a253cae10009088e08a806d0c5e205457087530f96088c50d89431429088e31b8ae10632101401180910176198434482230106273c05d85f084472a8405d831915c22ad4345844f14ea10140118091081a102c1cd8395003a0e641cb86d30fd2357c6ae85f31ace193c34e8aab1ad2170469c82230ed201e40b184a68da70984202802301223532345c40500460244315c62b1ac209846a8462b84c618aa344c01d0d163f846cf809d01061a24780468b9af60074050809f01063b34344d2a3139d19862028023012202ec00e82910cb22a743558fe11ad6027c0418ecd2546272232cc29108a63f843158d608c6f0e6c1cb8b568c5f0a340c8462b84d23dca310c2050c2f1924305428d96c60a341488a5c865f2a4c1488a12832302ec00d4115880a008c04880bb1582288408a80f103220cbc0d480f114422b04148840d080a166c41486530d8a2ae43558fe0865f114c2cd8aa48323298c0788ac1052202ec19789d5032234941a0809b1d8506460d081a513460644552411594422b0414884050046024405d8319022a20545708aa508a6358404189d506fe007495141158632) (ReplayFast.packedGroup 6 0x9ec047866d035e167426c412180c202a418c861100da206c40c880f08e21034205801d080a1b04090819506ea04fc141807900f6147c0b187a10c7e15540c8822f04b60be4176844c832311c43088399072e07540f584d5095a03b40c88a370a9e26820c8cb4512b624ac0c88a31146640fc5044191860a153c4c589a513361ab437f413f880a008c047866d035e167424d412180da01844078405081a1b04054813f0241063e226825a827f008c202822c824301b4030880f080a103436080a90632184440d881908e2102c00e8399072e01e403d8163143e2b9c3d083a70aaa0bcc1a581d503d6438c256813f09aa24dc060812101b22b1455e8a4904162a4a090ca9b154628bc390860081b30e5c1cc806d101e102c202881b0aaa0bcc2568ae108a60c7c1b5832f024214cc3689070815300743a2402580da018440d8ae11032203c00e802506fa0dcc0548ae700f502a61cb839b022a181c4f889f713d206c44f686a908a641d2012c06d00c2206c40c880f01520dec1ba84a3072e0e6c08a860715c201841ca840501b208a40c78bb703222b1455e8ab515562d144ad892b04ce286c141820322b2009466f419183223f74333907283231bbc4898ff4831f01b433d818f163211320c7c2f921c608c206cc0d900d902a61cb839b00da203c08a8607103202a411480d98e7603c2054c06d10362b8401184050152491c1bf83190945031629785330b3a279a05dc395072e0fbc5c9406d80da0642050caa3091e2852036c0d901421034064831100da27c414a89d9018a1a744f581d3000d01b605080c9003a0a6c1448a1b069a01e4168806d0142032405d80d906220dfc0d4840b0046101488e8163036e2a140478525044a2a8206cc0a103220d04168806d0fc208f430880d906260e7c4ae88e7113e032405d839b072a12840c780c103aa0e2c14d828b094e26243ce89e50762001c0f4868313d50ec603687e1081a0e541cc867b0d3a1754395879e871702840c8823d0c220b4406c831300da1f841a0818f042a27c21a0c9dd053628d2189c9f305362af216ccf2d1c863ccc1238dd8847b02840c882d1047a01b2168c0a113ea0a6c560428b85360a444ed423d880a04a422d823c8363188c4f68ab50c6a2ada078c39b072a03c206cc39b072a06c439a80d901e317a487185e281b302ec0d887350ea20e6c1cc839501e2028405d80c9255a036440e8ae10eda08f61ca83970252128c11e829b14e903c63f4871b0eda0a2c07841e983a6077451a86851471074e4fa868513e106c60508029003a07d4206869d0715048605380991b390456206801d00461014013839711a6231436040c9819227c414b8a5c81930a6c14e89e0814302ec20684050142080c064806d022a04840e981d503d20d341d881eb0362194c40986c104f906c603687e107360e5c1688685155a28c40c78611226e06c2168c39b072e28d455e818f0c22088e89b822283d30324036853903a6048408a867b0682028410180bb081a0e6c1ca801d0732101403d81eb03d2194c10685a30d8209ec3e48025195a45a2106c023080a0b420f4c1d500da0e6c1cb882121220b640d8820c83a7045433d838a82430454050820301760c4c39b840d0736074c0f687430be904561a080bb01921034090869d022a07a443b80a100da20841ad86a10a720e6430187c9227a4652090c121071702ec12d83b083d3048456e80a0824304840f583b08243032403685150a720ee4206869d03aa0d040508203017610141c583b103d2048432983210b46142413d412180da0e6c1cb8821212208340d881208a731d443a9882087170e6c1cb908f03aa080c1ca83b103d209fc012850920c2414c1c5832104190e2e36e838a8a2b103434e83410142080c05d839506321454668802519c2142228ac319081a1a741a080a1040602ec2028639227214262ef839500461014047802522ce3f2494f90528773028405d83b9094f0d3428f43b9819201b41dc876d080a008c1a0840d0d3a177c05083b90ea20d640478203017609ec5d8827e87730d04206869d0bbe032403680a1040602ec01188210ea60d6c1ac85aa868303241a0806c82430484393806d0fc20ee452d8a5f144e17148e88b0687731c9c56a83b9156e228c51b43b98e4e01b43f0875d125a258c51989230b890b660ea81d303d208343428120845306c455e822383622ad430a8aaa841b2ad452e8abd1556152451a41b19772184c30d8aac8193028420684051582083431c8223053a298c1a6822905b2032457084b3102a06c457d87151afa435a064c2d9072e0e6c050822921222ae45608223053a298c1a68295140a080c05d840d072a0ee4563861b07de2b7432781d503d21a745578a39112a16843908963124603242e443b9872a0e5c32883ee85b30e5c1cd80a1045242445608223053a298c14a8a05080a02ec22d8a79255a0e541cb823d12d62b72114c0a11582088c14e8a63069a1014206820d040602ec1cd8395072e0364360860b0ca60ee4321881f08b629e434e84510452166c0518ee28453080c0644223841a2b040508203017610341ca8405072e129c11186c1077208a2111c4a701760e545608397044608a653c84511f9e0f347e04223872e0e6c05090911572129c05d83950fd21014206820d0c721a9c56085090c22))) (q (q (ReplayFast.packedGroup 6 0x64478e8af8816b02a42e340a1946a07645004095804a028404a84cf0996170a054c06d103606dc5a68100812b009405a80671342009403680a1103602a4308829b00160afc04a80b501ba28dc180879307360e5c1788337069a1dac1a78351143a183c4e881fb0352020c448821e81bb02d4012806d014211c407182f301ba0d7a071d12b1036007401387a7218206e407140b580da0094050829b1036002c15f80a90c2202540308471061a1c8c3f58119022a1cfc89592cb06222ed41c98fd5035e07e40fe834d17421e9c86087550169045640d8a3b06a2118c84b8a7f0a5e045208cc06d0142009414d80a90c22206c00582bf12de025640d806107360e540ea92cb0232025439d85eb176a1a6c50881d9140d04660ea839b072a28dc0ee81d9155a280c066c73b197102a6012829b00da028440d800b057e01841088801022602a40ea92cb019a1cec04a8a3703ba2ab204ac1d52596206c030830d0fd602541a88463212e29fc297811503ba272c34b8a8e822b26fc34b8a2c812b025450840cd83aa0e6c1ca8bb50bd228440ee828f156502a6036802504220a6c050881b00160afc400811300c202a4066411387360e640d8823b0eaa04fc39d910a819b01b440d800b10020afc0308f4512522ed45648115027e2e8435490bd1fed02a614d82110c6a1c8c7a28929176a04fc7eb8ba08143009414d806d085a02a408c86350e46028409080610262258c44080cd027e044c999806b03fa04a60948a70822701b4012829b072a10b4054811901420334090839b03aa4b2c865806100d604a453781dd1451033601281190e4601b414d8395085a02a405081210262258c4a786350736033422986f90cf606240ea88d9072a02a40368025023218d414d8ae1085a028409087230262258c4a780cd08a61be433d82110312075464083c725960c3456c865f0d4e01843ca839b004610141cb865513f2423c124809102be044c6c0837d012e3b8a0c4c29b0c6a1c8c186845315b21a9c09889631102256c880821107360e5c999806703f20b740fe860f0fca2aec4cd8bd309762a42066c02502321c8c036829b072a10b405480a1024204c44b1894f1102256c8a5830d0c6a08441cd8aa7019a06240e981e9153a07f4354821f05321bd20f4c39b07320e5c3aa8aff211e1c6c2278a150eee25f20e9c40d080a1a9c36086f70c82113a0c4c39b07320e5c42e86550e361ddc3c385f7148628541a292d5211d033601281190e4601b414d842d01520284090813112ba227c4b18881061a0844238839b072e1cec39f8a9b0caa28bc0ee846705960adc4cc80cd142a26bc1a6908f0c322baa090c7eb10062a9a050c7230c6a084440787f9176a018439d873f1252200c54d8a2f03ba3d1412180a0823302a4012829b15c210b4108847100da008c55184530232203c1a887f908c62ed439d873f125208ec5568a3703ba3d14798824322ee28746a0808313a21b24973411981522a8c229802505362b84216821100da0e6c1cc8ac90fe201840908755027e184408c81332172196a09fc39b072e04543034119804a0a6c1ca8ae1085a02a45518ac90fe20184036821108a604843aa844d08e20e6c00e8399004e18443208aad02661c6c3d5873f125228dc0ee8f311ec23d7c7a7837d06e61a1c23d8e9b140637840cd8b8901ce49cc4e88119031104ce1cd83970eee1e1c4be8a4b143a0d14840412195920e54216806d081a0e6c20286c103622adc3548fe119de41d422686550e762d22054c025053610b403688190e6601845da80a90fe2048453d84d100ce2692090c06b004902a614d842d0e662ed440c880101521d441cd83990e361e1c3bb8aa7153a290c35482b50242192c0358a6c82432a7440082110cae2a6c25c872d0266118454640a98016018423883972222191439c87f10bfa29b2012c01d004a1f8409080a90e8a1dac8d240a98fc204fc054875900da1fe400e807b05fa2bb412c9036835f2df450d413f803a1d1409f41a98322151c56241918d5a1ac455a413f8c6e01b43fc8319003a008c202935b07020e14048834f027e443481b917b108e1eda09fcabd156e2b2450e89d10d520a442b24121804a04844fb813f13d20d443f0806d13e2200c4f9831d0e662ed42168287070104fe036812113ee0d4401287e108c615fc036812113ee425c4dd8a7f13ce03d41a880250fc2118c297813f03b6184426684cb131227cc18788a6827f01b409089f706a200943f084630f02002c4f183a10aee449c4f54121804a04844f489f10fd627cc2678989099601a44f141218fe227c2012c06d00c2203c40d8819004a184409089f113ee27a44f98453168a259448d813f032a15d4062c0c50a6e26ea09fc06d00c2206c012812113d220644f98611168a258c4a789f108a6203c4fb8ae1081a101409f86c113da1aa48be86f6827f018440d89e9103227cc5a28963129e27c4229880f13ee0e6c1cb813f050e1bdc35386ad211e276a09fc06113e2206c4f48453101e27dc1cd8397027e423c4ed828b0d5a3f8209fc061103627a440c89f3168a258c4a789f108a6203c238840d003a101401386a70ed61b1c37b829513b2287c535831b0682262407381a301963722090c06d00c2206c40c880f081a101418c80a90242081431b86490ed61b1c1bf8023080a) (ReplayFast.packedGroup 6 0x15c4240819b0a0e13fc4e0854d14aa11844a8849900a603ec2698a5d14b2297c31386f91382260c1ca8023080a0f1c078842b0f66235c1de85ef207e28341ac855281f700940648359051903c605186f681db009406d806d003a01e405d8a6501ba297c3c08a2707320e5c08a87b715e61f8452980f1246203ec2568965097603b441d848106662642078c02501b6007403d806d00f202ec532878115ea296406e8a5f022a1edc52e862714ae114c3dc870b15e6294c3f08753144e2954078895b12c62594880894f1076049497086a713821bdc064828d06b2120457b8990822b009406d8a2700da007403d80bb14ca037452f83050f022bd452c8a570cf6297422980e700c2189c428812112c60bac4a787df0d4e1bca06ec7810e66483205dc02501b61ef406e8061104e2b84012876d017503c603687b70fc200943dc87332462297a06dc0db01e228ba080c2ff124a0b1c143888681e303c403081b105fe01b45708aa1053a04045218339000e00143708ced15461ccc40587b902c62a9a080c0f100c206c403680250f0e04548d740f180da00741ca87e10f6e02a4550925d053a1fa206dc06d01b61f843fa880710122b149348abc81b70694036801d00f201840d880db0f02202c57987b915c203c417f811503220ce41b480051182114c4af810115790646036801d00f601e403081b10f021ee438e8af515e6202c0d28119149629245208a4508a642d4313897112ca2b6419d891b0d4e282c2ba852f1ce904560128357123903c60368115067a0ce44df81351449036e0d2806d03520644382878701be036c078806103620094206840515c206e414380c90ca6080c360820c837306e403040f180c206c401280f115c20a340dcc06d003a01ec1ca8007000a006c22990bd00121db41a48aab0b76332a0c4c189146903c603681910f0e037c38281a9034a036e56a80db06d223044af875f24621d8c390861101e228c20c8c061036206420d9c2030419036e51b80db149506c633d8121035f2b8443b41a980c200945708827000a13442274191804a46ba06dc2ff1592138445e914b20624adc297856f01b627420b1c77702c5062651d817b87360e5c2fb87c514121a9c354908f1465058e4928005000e22f436792bc824b0e641cb87df03de0bcc4e084ad25c22952054c02500da037405480e6824300940368c4908990466012806d051a0a742468a48822b01b439d87330e7e28c451b8a35053a25c2080d2310ebe03be3918a2a81bf0cfc19c8a4e8143037c05040b5867e256c4b3914b222e1f1c1b682970169039e3758a5714be200c52e40e39626278206ec497062e295a06dc59d15290366149829d1401033635386a9211e296a065cae10d7103163a8875304ed02d606289f6804b0074012807881531ccc5da40258152032c06680b500da00945408523169a1eda065c0cd00da00943f0881b10322a04551911d0e7a02840658a2f0182266418192310e4a44ea065c0db0195033605a806d003a01ec07790d924e6033488e90eb0e7a038c0bd80d901ba1ca206cc06d016a007403d80ef21b2033439e80e30ab62b841cd8023080a0e5c18c82a715ce036450f82f1248e1dac50d860f03521a2206cc06d01ce1fc403080b5003a01ec07792730046101418c82a715ce287c0b182f505d6491c3b5844d01b1039e03680b5003a01ec07790d9019a1cf4071855b15c243ac394845306f1038e407910681bb191c2ad806d0fe22b8403088190fe203744bd894d0ba2038c4ef80c52061038e22987f107360e5c14d86350dee1a9c35486ad01c6068c2c240e39d86019c151898a81bb257c2e8923125b22772066c01d00f6156c05a806d004a037406687e110322b845428a8708a6039c1a780e315ce25ec4f2895f25b1039e3de855b0816101407340ef8ab602d4012806d0816101489580cb145603743de80cd0fc220645708a85150e114c918895b2296038c073c9c50aaa066c29b8efa81c704d452090310a5e14cc2ce8a7c819b0094066806081bb02d403680251516203c0308b4d01ba200c5858a86816b01b401281b7035643b40658a81016a2714540840b080a1ef42aa853700dd03363f88a8481971cf405040b5804a01b405a82b9223a1cfc5da8a8a816b01b40d581b3032a009405a87e1101e206451d80cb11862b2205ac06d004a02d451580cd147502d60368025016a03765428ac5019b1e0458440b580c206dc0d581b3032a01b4012840b080a114c40180b510ca032c3c0835108c62c242a88995150e12e40348a6681972a2c4eb89a50e7a02840778303222902d600581ab03660654012806d1206247c05a8a8b1592275c4d284b1098a03bc54c8a7b0a6a0f3424f40b58f020d442318b090a5e2a1c2b9873309fa1ed2050c3950732148c248409580ce2792012c06d004a025405085c71f7a1892050c01d00f20254012806d003a033405a87e1101e20640508a35158a2af4159830101961d2c0ff899f12ce0c6c0d9807b143e286c0fd8347116203b409240b5812a0094312831b036602d2066c06d012a0094238801d004e0304073831b0366028405ac6c907060d4424380b481430e6c1ca87e1103228d455e87310c02075405081dd019a2aaa05ac351069a0bc42028023011e02d404a839b072e286c4e7876b158a2a84570819b0c1e)) (q (ReplayFast.packedGroup 6 0x2ec0c486fb0eba259c88b836d033e06644d58135137d02ee185897b1302257c88b875d06da1c8c0d08a2b0986263205ac095067e028403d85ef00a601b440b87e10efa02ec51a80b502f502ee185839b072a249467688c10c2208a4450873b0bd2075481c40b5861625ec4c0895f222e24941b68a350342186c4c6875d098603ba050c07b012a014c036880d102e1f8455e8ac9053a1aa419f80a1146e02d4525877d257e249205ac09500a601b440b80a1146e0bfc4068ac9067e01ec55e86a9053a17bc3f0839b07320aec3c3848d143a080405a871b0e7608a45568957207e24c488b889706da027c13540a180a601b44068817159201ec55e86a9012a0a743f0839b07320ae439f80a114961e1c38d80b585ea0cc2050c33f0efa1f144c0911706ce0c244d08fbd05ae26d203dc09500a601b440688170fc20e6c1cb807b157a2b2455b829d067e04fc30880b50eee1e1c0998a4b08a229dc32489f3060e02841b340b580a601b440b807b156e1d541cd8399016a28dc15c873f0e3502d6029806d102e01ec55b8755012a2af414e880d15921f841cd8399016a292c15d871b091a01ec029806d102e1cec5568095157a0a7455b880d1592009420684050d8e287431b86ad12520abc4f981dd1e7102d619f839b072e24943be80a1917a452c96387c52086287203dc09500a601b440687e107360e5c03d8ab5158a04fc19f8611014228d4392839f12b625744b3914b113e445c05a80bb05760bb4524860f0efa4b5205dc06d00a628d44068755012a1f84206839b07321014226871b0e762aac8458a010202292408c848d0d8e18dc07640b5812a014c036880d158a0cfc3f080250eee1e1c3e28a490d4e249431b80c8814301b4029880d027e184404a8ac5067e1d5418587e1004a0e6c1cc839705721cfc38d87770ec6256c4b3914b222e1f141b386a7211e0a3203dc09500a601b440687e1014202ec05a80cb01b6037403d8a3b13ba0cfc0788a3125ba25c44ad819f0332452c4d589bf031204d43be8a2481e32774320806b145101ee3aa80dd01b6025403687e107360e641cf8967222e249403d873b0c8210b438d8787147e01ac4ef407b81ba032c00e807b01b602543f0839f12ce445c392830b00a601b4406839b072e03b4847848d0d4e037c56c80a506d903b6014801d03ea1d540368025072a0abc3f4818e81bb032c06d809500a601b440687e1081a101431b86490c861a9c36380e706160374392839f15b22574228889f14de422c4fe40e78542006a06eca3114521c8415240db853a0252065c09500da009406580cd81921e8406c40cb80a601b440680950eaa1cfc1cd839905721c6c3c380df06161f84062895b12ce452c88b836d0eaa1cfc1cd839905721c6c3c380df0eee0e5c0cf81a10332032c7de89a50bee1f14821898a81971ddc4dc8985134e17dc18a80f90f0a26a2062c09501530c2c05440b581420254185805300da20343f08abb053a0cfc0b48a33016a22b41b640bb81420254185805300da20343f0813f15760a7419f8169146602a44b3911706da02d60cf81a113623ef44cd40a98fc21d8a050c05300da20343088633027e04a204ac05300da205c0128a5d14be0254308861b0c6a174a04ac0250fc201b40298a5d101a299404a881714be02a41cd8399016a1c6c3c38a3d014225ec4af801d073e289c5a28a530a1601e205ac02500a601b44068a65102e297c52e87e10e761cfc52c8a27160e256c495914b014228f405a8a5b207e123450640b58fc20094029806d102e297c52e873f144e1cec52c8b0712ba227c39e8a53012a203453280a9089a0e5409f80b51252278464081dd08ce13344c840b580da014c40680250fc22974532881714be1cfc513873b14b22c1c4ad914b014228f420684050c6e123436340a985720aec5138a3d060a1c94050897b12be04c43ae86110c36174a050c77d068a0e6c1cb85f70f8a03345064095804a014c036880d14ca297420684050eaa18e452d86a90b36165c63880a519dd014e036805301421f8400580b5012a00945708a5d0152177c37382be816b014c012806d081a0e6c202867b0f5a018406281af0cd5025605a87e100160094062805300da10341cd84050b8e02541b182bf0cd6006c00387e1001601b485e84b7074502562e380b50152014c03685230816025205ac05300da02861cd839900c21eac3d280b501421c6a05ac053003a2b84002917b15bd02860128c4900c1025629380ca80a701b400e807900f6014c15c873f1f7a1e845da872900a601b400e807b00f23ef43d0810700da007403d807900a61cfc05d806101b606c415c8bb51606037c7de802509021e8405080dd016a025206ec98f13120a5c183836d117a452c95b9031130e14bc299859d132d02d6036801d00f601e4029873f0176018406d81b10f721ddc15c8bb51f7a009424087a1061202d485a8067017601840368053003a01ec3d089f30eda128a06dc06d00a6007403c8fbd004a01ec3d080e28177014c15c80a880a701b400e8025072a036c05d8a650ea60374076805324ba039c030844d0f9e0bb43f4820d0519014e076852f004a036c036801d00f601e405d8a6501ba297c3c08af50ea6289c52b87b715e61ee43f08a530e1648c45708a5d12b6258c4b28453125644044a7891b0aea) (q (ReplayFast.packedGroup 6 0x21ac8ec8094833711ec59040a98336438c05441b184e60dc415641af8abe137c0cf41a9a2aa1c4a0cfc47b006e1f9a054c0ad21da02a41db923907de0a1c2168257201e42b423e915d033e1cec3da85e906fa005438b82ad243e09bc11a8cb705ce0c840d084ad09ad068633784430bba034a0cfc703264506268ae81550fb62caa079c1cb106d02a60cd80ad050e10b4193866f0312095c92e80a9247a403c85686a1005a050c2d985d50f2a03cc00283cf1ae635b420a83a9119e42fc043806e83370edc0028191814a01ea0c7c0991e610626223863910b505ee0b2847e82df45740b4c33509f61c242f441638d8a168c13d4139843a006a05fc19d005611b405f404b80961f6c0c08fb9003e04e2064c47b0191055617890f10b4504fe3398482826b3ec446b41098ce60422099c59b058504c61be859b190504ae13a80bb8176216a094c14d12e504968bd801722ee345a090d00f000d046668e8fd31d1d0456978841e822701346da40f38886041c07987b50bf249b2083c443020d042627980d2820f13cc33b80d2820b1a4c00d410189d2111406940fb86220b3a07cc009003503ce22180df01e503d612b856a81e7110c31c90b301a503c61e9823e81df037c27d400b80160d52076c00b0209012e005804a81cf002c87340e38016089a06fc00b0f05037600583f681b7002c0eb40d980162afa069c00b082100ae005802a819b4c840f388c90c3e3b4a064cbe10749014e1278052814309a415e401380260ffc43e81e2812b11ec287408789be1574289407b80da032406988bb00f63b740438eab03c22b7c76c8c5d0129021e06988bb1da2032403d809b014e03341248eab1d9e072c03a8031009e10841e7838f010e3e2c46888c918b6315c1098219111a235441580f30141035685e800881a722ec06682530011033645d807b0ad63b72065d25d000d032603680a70192006c2b58257000d032645d807b1db9031676590e31d2502ee3aa8e04816b14d41dd40a984ae1e5a050c1cb049e19948b591aa812b002c01f8d7504ea111c208803f0b9e1e2c363407b88920224768406d8136152a029c41b0cca072c85d88d111922234455812b1055000e06a800301a500a600591d302121f6a013c05908ea110412e816f0789009621a83db07824aac1df4023809e0f4426f82da803b0b8417582bf050e0e1a005c025012a2974036802900a6025455e80a10c2201ec0058061004a00740118027072e1fbc5628bb505c20bb415f88c5050e032406c8ba304510286308839b072e1c2c39d82230225025602980290c2201ec0058061004a01b41cd83970dda2dd415f8bb502261cec89b822880a700a4308807b0016014c03684050e66132c5ca914908b62ed416981db027e29d430f8a70805301ec0058053004a02d40148a59012a130452983a10785025601280950052289c15980b514b2028403d800b00c2014c036840d080a2dd452f8781212e1d2418280a91382294c1d08a510966295407a88a70a5e225489687db12b60cdc1ad8bb10b4622a4506864903f62782014c0b50142025403d800b00c2014c0368805053a0afc05d8781212e2ed40548733150e28dc55689d107420acc17f8199067a29dc2598a950e9e03d406280cb156e037450e835b005203340ef80e7140500a61018029003a07dc15080230b55033606d80cc81bb0804355912481b700740aa40cd80da014c84b807b00160afc5da873313a21014011808f1a723a4c0418a1d06b62f0a065c39b072e1882062c0a100f60184402806d00a6025405a80bb212e002c14e82bf176a1ccc4e88aad146e1014011808f004a0e6c1cb892913e607747a286552122287415780831a7102ee03d80610fe6002c029802516ea130429540b5814201ec005806100a60094036873b016a0afc5da8b75099e3e3c07187f30e5102d6036873b004a0e6c1ca80c9053a0a5405d89fa814301ec030802500da0e6c1ca8a5d01422af43f78ac5016a1cec5da842d0192036405dc1eb197102d60128a5d00da014c03d806101422af43f78ac5212e273c19e81990f02025451a82ff001602a454285d914ea12cc54980f5114e225429789670fb6445c1ad828d06c902a603d805300da1cf428e87b4814301ec005805309820b7c02984cf133e01ec7c78854812b01ec0308053004a01b415c873f176a025452e8ac50fde12d455e409580da1cfc15c8bb500f60184029802516ea133c26580950fe61cba04ac053099e0094242899080f701b4029881700f602d439f80cb018a0254050830b0fc202ec19f80a906cd032e2f7839b072a1844311822903da17a2054c8c112be025405480a0818b02d404a806d004a033205dc0b5012a0284185805300da20343f08ac5053a02ec0628967222e0db40cf81a113723ef44d240c5814201ec029806d101a2b1430d80c4817701b404a8053101a007419e80df13ae04d403c40b5814201ec04a805300da20343f080b5158a28ec30d829d073e259c88b8925149e05a419e89d7026a0b5c4dc40b580da014c05a802501920a1c202840d101a01ec2f786c103660a3205ac095067e02d405d8095067e0284185806d0fc2032c52480db25820db206dc19f033226cc09a89ce8197028404a833f061601ec3f0861b19d902ee04a80a1061601ec029806d101a1f8451a8a250c36) (ReplayFast.packedGroup 6 0x67a0fbc33511e90746841869922cd06fe9818cd68153052c05441b7878e083a076c4db01da13620dad1b9168103b623280ec8333209c911835d037d04f64a2921108e20f1c56641278e12216208ec5a514c1041649c90dd218902b608280ac821b11d40c84105a47201a603780690009027e42587d70f16034a034c0a700d20664082809f014a047404d8d22813f049c03487e1013e095c85e925d00fa005c0a88191088211d484181b304da47d41738103210e0ac48f986490469027e0828199024e01a43f0804b04ae20cc31e8457021a158c3e08bf3013e340c1ea810f17ba1334574410d8ac61f045f98ac304ae20cc209838d00f60edc04d8c19183a33ec01b83d5165e2f7447688eb09960f9426684bf0966232c2728c0f1a622ba45f28be907521c842da810d08ee23f424e41058332049c03487e10096082c3e081b71d7e06d41c28105178a485c8578b1b027a058472e41b7809601a42b1812704161f040cc81b7036a095c92e807d002e054429086a11e9619742ac84e71cd106de0258069024e082c3e081990fc2095c419863d036e35b47038165021e2ccc57486631fe106de04d8d26833301a402586d9014a3b72093c0690fc2012c2cf820d033206d409380a5023b104c025807b1d9a080459783c70239049e05284230ac61f8403d81270f8206dc5f941b58ac61f840da8ebf1f961f0408281f6836b158c05287e11dda1f0412b863d17e506662b187e1036a115c3e08bf303ee1f749a8912d06ba074459281e9033201ec1f283d5179906d62b187e1040a1f045f992c516f206d412f420d80d2012c36c820d269e1b642118563014a049e784825724ba01f475c803b028601d40938dd2841b1b64105c0a51dd908166c5809f1dd9080622080590f82108c2b188eb0372112c470825d0bde429c2a083c483ff092431e406980d201ba0d4c261035107e603a86db085e19a413081f883fb1b6c33482610bc21e6a0fdc143247907e69b190ce80d301a400241b98882016436c8563085e1f0447988eb0896245447085ef219e0f1420081b880d3029c03441b7a58a11d2034c01b036e07e43e085630db21f840258069036b4d449628257055901a65f9923d250a06d45748069001e2f720fcc005014e00140fc900f003507e6025900b0036158c1ea90ed247a050c81784df033e38520dbc1b7000906a633481a911b506de05381b7003507de5f99351175106de00290e300120cb4037841324ba00b43f0804b04ae18f491e814321da403c14390e3032a158c07881f70db21f045f98b6b036a06dc0d68ae905620ab45e28b332432080c1428309067a2e3c11a81df18060d9432688c1181e257c44a41f7813636940fb8d10824f137c09341f787aa06ba0d4c94b0d6d03c61e981a901e107b6219816d1986213c04541eb968e2d9c5b440fd80de258473940e781fa039c0f588070fea303a0f5c0e701fa2f143f68bc082c70f940b180c6817f02fc06941e98fba1f5c17187050ee900362c0800c83cf101c422416b882605aa0eec24b03b9076e03981da81e3104c07841d985da07620f1c4f1237d049e20c812682d70f5c0b541dd8dae25fa088c6cf0221076e1c686ba83b30bdc1a141d784720b220bbc58302ed074e38387110f6903b607684ac818f031c93a82fa8097438c02541d18f4607445fa8805175907463ff87fd0fee2eaa0d0c1bd206607120b4c35d0051058e3ab92b8829f06ac15840eb8f9e162441340e781fa43ec5f787ef175103265e3890f181a21043fb8bc8815316fc04a404b800a012c05488bb018b403c0c840a98cf6308402588bb01d610fc073866f04ae11f431c91fb0cd61814422404b815205a402580c5013634fa062c0f5014e3cba05fc7910661012e05f867b1842012c0d0816903ad02fe02592530cf630840d081690189012e075843f0cf6308433780bf0bfe074c31c86fd0096095c856847d0c62203c897404b8096058c0e8404b81d6016402581d8817f032486a825702d2075c12b80c9007e05a433d8c21017e031605380a5018902fe07280be819305a4064814f014e3cca0a7c1690192053c0ebc0a7013634e20a7c16901923d141ec867b014e029479a80c50aba43b407282d881933d141ec80eb09ba03d412b923d215a11f40a185b302de1e540a7814d0192026c6a140c9882a029474b80c91b79074e21f866f0bfe21120b4c67b184202a40b481d303ae068405641d78cde00c4053809b1b22357c6c99239247a095c26f855d1afe050c1ea82c4834319bc22180d3020e095c31c81a083a703d445d41d181d610fc33784ed0bfe07642d1805d04f5058e07584f709f210fc33785ff0c72211489e869d0f52058c43740bfa6060164075843f21da3e1c4a382e7017d012e07584f709f24c0c21f866f09da17fc89e8279203e1a7437e833103a6012c07581d30cde1a6c3d481d682d305a405641a1834207420ecc43f0bfe1bf41e2878b08d1074634f9127260d053e01d814f00fd058e21f86050b6207440b141d7887e18e443786050d1e16c20e9c137210505a633d8c21247a050c21f866f0c72095c075930701be1a7c39d87b5034203d426e80310136029486a81d3029a00540b4864f0c61074e6938d2d1a5e0f545944087882a021a0dcc4930a75016e933805b018e42243b9914683672b4c04740958832))))) (q (q (q (ReplayFast.packedGroup 6 0xd407180bf19f634bc02688c90cf2348205fc0a5013600d407180bf07aa03fc6d48d0f009a232433c8d5681ff1b3c1ea8d03009a4374477820f00dd038e8768d24806b026c05280e3006a349405fc25700fa026c1ea814d1a2e109420980ff0cd233fc036d283022900d6052809b01c601b41ea80bf006a04a468b865f084a0f5407fc1db1a0502fe2098d0f250636cc08a837d0b1202fc68d4035806a03f60a6817309ea32fc09d403587aa109432f86cf1a2e01cc27181db006a170467e40e387aa00ec92e8d2516b23314124800701c234ea05fc14d065102ee17282e70b361dc40c3400f801e006a03bc24f0011003e00780bf00ee02ec80180a5013601ec8bd801722ee35b205dc4490096001c21680fd0136038c6b9925101fe049c1e780bb014a328403d40bba4a20434224804b088e43d405d8143223205744b48cb5035606b4083812d1d0a394c0f08e48825b00240588417205607847cf8fa7245a42a438941279f323d6c0f09068821b38ac6f181e11bdd03fe095819081fb43b40c840d79a62078469040bf801e035c03b80bf01fa400c090819081fb400c0c890bd236e039479d905921b2031c20b8f7f1ffe381c07f8e68817f049c071819121aa0924928842d194243b405f8fd3001248d420b80fd2022383473780ff80de0e3c027849481fb105c7d28f991ca63e7c32f80b9120e3e8449a83eb0b52318a03bc0d7085a003c03b9003014a3b3c23a826d00b21104923930308d6055c1bb81232315035e00780d7065a016c071d0f70321035e007832d007e495c02d40c7806200bc6ee40bf806200bc6f140898882016407184ab26ae47ca032c59506fa0164929846b011a1dbc911405b813635ca015c183107e024c1a980668023108c032400f91760044007802b00b601de1ee810c80d7182434f406786621e3c05f405b885a00ac04d806d007e1a9c65090d52472092412980790286001c68b84e31a76016c0338d4c80b7016c1ee89592556274a02ed0f92261016e1ef843d12b212942c1870100ba01dc0be86bf018d00ae0c8802b24a2016c2168127194201ac0448fd301ae3ea405c8f2681af0f3c1c786cf0cbe10542ae820f043203f4475408980d60f3c1c7802b085a049c367865f00ea07247e9806e80d7328401590d50492494402d81270d9e105479e803101ae24d4863806b1f3a39442dd821b0026411202dc449085a00ac093805b071e02241e786cf0cbe0fac7e98a7301ef0724037405b832200ac21681270d9e016a035c03f00f2050c03593612355035e367865f082a1124245869080d70814033c06f00621b3c21284150aba04f42d98c63126a155c93c88f3002601ac22a405b994200fc03c814321aa09241f58fd3040a03dc3ca8799198d00ae09381910056026c92880671aed00ae04d8d6f07d60e3c04d90d51942251412485b308f1003e008805b001e00ac06b80ff014a49440868ea51d720f7c0f08f1681ff029407f410da266016401f9251190a01e4104820d210503fe91c8f1a81af004406b805a80570044015805a81af003c0c8402b84ea0434007c4fd085a003c093812d08ea09b492d908324a6110402c803f24a243b487a819d005603fc06b91f3078a0dbc908412d836e49448768ca103ee0e3c210804f043e3d240968fd31f55087e7e98e8c83ef3f4c83641b7884649448768ca120320e3c0278e771e923e34096c12d1c29049e91c800681d3108c2ae853c801f4944224842d01d204ac88c8cb5252e111c02584fd21aa43d41248143035a06ac05d810700de137c0074107928e4c149278828801f1124030800f05821e6407b40e98892088205dc0df15e643f490840ad889202b40304077887a160c4ac84a5002e458c802405b802210b40369239000e435412990ed194248e404d8d171a0635ec27e805b1a7635bc1c78421009e04b46a640679a7607846a6405b80b610fc1ee8945190a1c04093874114c207dc1ee8c85128a274c08383f880b710fc01f83df0bfe1c0402d8d750b45004605d842d043e00447bf40658aba420c0ae8c4f122e21b424988f1036e47ca008c32d002242f4334806709c601d43538f3b000e00c40e590ed247a497470380170162023433680650db21b540308131200d0196336806f0aba1094032838f1ffe4a1454f4065882a237c41780650391019e0728e68802319a403a832d01ca109420a86cf217a00440a18e6909c605246578f3b044a381c0e5824f04ba09b4138803b0722045c03b82a1133a019c4f7401180ea105473484e31e76072c127822504ba46ac1c8888b071e004443680e91ffd0896224847523863ffc30e806f071e07220d9c44100b212a425281b28447095c92e807d0076056a10fc0a51d9d071e0a68443037f05cc27a91bb239e071a05dc42d065a087c0df84490176402c110c04b000d02ee805827501763dfc0f09006837f06fc10fc0a5043d07ce94b847504424cf42f390cd03e5087e776929700f506fe20a844901ca06fc1c78421079e42f463d8f571e46391c025885b196a01d42718f551e8a3d4c33286e110e506fe0df8f57252e3d320dfc1bf04a60aa48054219a5ca35c495441998b361db408f8198842710645f09026827b157426f813c841b035c01541a98f8206a2105ce0307123002006c00d2309081627184df1d0108062ae84df0792) (ReplayFast.packedGroup 6 0xf54209838d00a6016c03a866500d201bc211855d09be07240b59279119224141d4804d21761a14043814312e63d140958de680d30f54209838d198a01bc21184df24f2232485d800880b7029403d80e500a6016c211855d02d63e340958f8880b7039402983d51caa3eac7cd8c912232251c09588ff08423e1c0ae8fa906ee4bfc0b58df10ab6054c8b2405387aa0e3432f86cf00d600cc367865f0d4e0f5406b8b59198a054c12481cd01c22d0c794837d03310086052801100f602cc224802100a608848174053814a02cc008807b004203940198413071a112405f805321da39bc334807500de109427388e900ea40447068f41009e02c407940538d4e02fc1ce8fa31f323c9492e8949002e3e84046806902623e9a010c05b00de008485e86650846039401983d50826014c09581271c060ea403b88c9019e241c742405380ea00cc1c6906b1d0e3d9c02780528043016c0378423073a11247d28c8f22ee251c09588ff1f0e005c01083ef1f4205ac2ad85631f4e048c3b880ec80b7039402d806f016a42f42f280750d9e197c21286a707aa104c1c68de31eb63924483824109ce02c44758f45022217841778b2f0ab6235c4388f6907760df4098853502f22d4c91640b58cbe10941ea8413071a3e64729810700e6139c4b981110f66050c46b80b50215016e1ea8b59198a09240708f408023029405983d5252e004402d8ed501763c6c788825724ba157426f807d0076050c0cf8dd281770f54059805b1daa02ec03a838d084a19a4065806f0aba137c33c81c91f02232436a8911009a4d4c6e740bb9d6e3acc12b925d0aba137c03e803b0286067c6df405b88ea097494b80b300660f54209838d1daa016c75c8f1100ea1994442842309be0724752927912e62324482814307521a14043405b87aa0e3432f86cf00b601ae03a80f680b7109436783d51d66157426f820f02d623ac0718eb48023420c0ae844100b2491c9819297014a02cc01983d5082603940ba846b06ee004402d806b21da03a42ae84df01d6095c91e90c90286067c05d8e351c7203c48718de681d722d474840e99d1a4bfc718406b80b611ac1bb908302ea057423a826d088201649239303252e00cc1ea8413071a109407580750cd201bc2ae84df0cf207247c088c90daa24441d4804d01d24a9c2d98493078a43b407f8257219201aa07fc3e51c6503ae072908302ba00cc1ea806d0aba137c07f90ed01d6438c6fa40ffa5fe067c0fd8e5681d711ac1bb908302ea110402c924726064a5c2098df51bae095c8648df3017603c46fc406d81ca43b4036405ba52e40bc019805b071a104c1ea806f0cd24a5c97a847504ba11ac1bb908302ea03942208059248e4c0c0038257219202ec83f80eb1d123a140dc871281d701d422484e70bb616f202dc413252e02fc2358377210605d42208059248e4c0c7d18f9f1e4a095c8648fa1017603c47d34011a10605d4072847504ba110402c924726064a5c05280b307aa104c075801101fe016c4b98253262e053a02dc113110a016c7b5810d1c95044e7d58df71cb204360a481af022903fe6628f8d110a3d2206bc38d00da083c0e488ed00e6232c089406d882637c40368e5480234c0c23a844100b2491c072846b01d6035c85e847504ba0f5407f86cf00de37ac0088e4e81af00cc367867b06ee0f541ce8b59198a092415080d7168503ae94b80eb205d041e32f838d1f3e3c9472985b7080503ae981844100b2491c23a826d01ca11ac1bb80eb0cbe4a5c97a908302ba0974209838d020e25cc0a1810b00ea01bc73783fd1c19042e7cf8e53266237ba083c3d51f0a03fe442800881d70f541c6811716b233140a982491f0a071407080750ab63d8c72484e7022102ce0599297196a01ea059c0b31fa601ea059c05924a6420c8ff815d016603ac1ea8e3d25fe032c1118dd0819700ec06540eb816601648ff925304463c1a059d25301d63b74929805923fe38f4271807308ea09742228413071a109432f86cf267e02ca075c47504ba494c22283d51d62221474e803d04a6333c0f940e387ca3dda06bc2e507ca1dcc192865b0e8630e205fd0e3000d016e6f388851bed00d60078449085a00d402580070136029407f805b01ae42f468f405b81fe016c04d844900960f540718107017e104c1ea8033073a11240258d45075223241c6806f0846157426f80ea820f00cc1ea8413073a0e346628d4500de0ea4211855d09be2324075c16b24f23552071c0ff00b6026c224804b020e42f422180e3029a06fa071c41307aa00cc1ce8449009635141d488d10aae0e24297858301c618a46bb80eb0f2a1b8443040e3882646d43db80e30ad22fb2075c37d01d61c3400a81b1055a1dc4101817723d1041e04d839d198a054c6a283890b06047c09991b50f6e082c2298bec81ff016c04d80a507aa0e3407f81071a5e307c03d8d2100ea19940e486e5193e34da083c0ff00b643b404d8449009600cc1ea8107029a01bc2ae84df021646d4596847b1a05042e1be81330e1a1a642cd811b02e242248f4920a820f01bc2ae8d03048e345a07fc05b014a03fc0e380a5020e14bc04d844900960f5420985830216038c8da82cc820f43b407fc9c700f5038e08c81151a2502fe4b9806f0286157426f819f1a0500d6007805b013635ec04d80a507aa)) (q (ReplayFast.packedGroup 6 0x39c58287bb1c7a0f1c1f6855b020e091c7624033813600cc048804b087219bc06984dd09f2025c04c80e301ce2c143dd83c707da156c08181070d3a3b143ca847b165904f602584390cde428412b90bd07da0f8458281892159026e04d8090827703340254129878e156c12340cd8afe039a04dc869009502460669009019a026c048843925a2033404d80971b89026e04d81259132001204dc0cd024a026c078c0970161026e04d8439005e437c85e8b05012e3bbc7728ee91d2e075c7568501083a03c2092c125024f4bbc0024125819a3ff404dc0970135033606680068223025c06e40cd800a4a6c06640e18f321b7c086868107e9021e04b8086819b106c00280e1019a04c4717809907ae37fc85090bd07c237c46f280391c4903360708005024e04c406681111132026409541119132137c218841b00660e3485e90a11c060f1c1d488c924f2025c6df40cd9c56026486285b91bfa234485e887b1bc603346f740e181c20014092889902210496093800501c204c4092889908f642f485083891c06025c786843908ba2c1478984bf0dbe2f8a092d079013243142dc8fe311a242f443d8f63019a3e7a088c099025103862188005024e00cc0388131022211ec26f80e108f610e4092896d0b3211641e3804d119e42fc1d68060824b026404b84df0862106c1c68ec9218a049446440e18872106c85e90a108ba0e2470183c70ab60384596867d097e2f8a088c1110267026400d4111887242f4850845d012e0f1c2cc83e102223c12098cffd000904b604b8ec48257025c6e04129812e3b1a093c8690009049693c8ea8824724d408641218cca49e449a868c823f0f84850411d81323fa208dc0991e71046659581550051041e02584390cde041c0e990351622118a08bc0991fcd04563cc8b30822742fc1b041119d623c1c7788e9d083600e2086c7990dbe1a32085c4ef01a50426337804b0872034c28c80e681df03bc0694107809610e4337825503121a72081cb2b0fb603ac17890f0820316ec066c24f032d00e633285b90072093c0e580cd201902de6e38dcf1b8a02dc6de40ff9d823a4c76480b71d7d009623792610049000e0a5865f0d9a1e64239890d1212155c42b8ca90d1a077c00140f78cf22322079c193034100c62dd803101e3086c59f40ed873a082a075c40f03cd031e01980c681d30b940ec40bd89ee02f2073cc890095038e850804a81c30e3458040dd81323b2a06dc0991d91035e04c8f32819f10d41ed846f08b20ecc08e84ae81973d943668f68818b101c22e40b780a2106405b40138cbe00c421980710b761b2c10d86950026081a05fc51707e6144205dc439009502d621581dc8167032403040a188661b2c12780a08163026475f40ad8b26398414087f90381002e005818e814f002c2d640a580163d8204dc00b1dc502460058e1a811b002c7144089801641ba043c00b1df101f60058e9a80f7002c7af40778016367a03ac5b9071a197c20d90c511a223242ab88ab1c9a1374732406d85620174156400580160012035d23b080e22da034c2630d69019605c8f5080b702e474b40598d1a14b41d5405385e64aea01ac4df03f1002e053800a804321348f54011919221aa007c66524f23332006c4450212060c41f92490125002e00d800f085a0044005800d018a0082013c7ad269216343509307053e14942d3813e804310b40078011001600340138191000e00848bd801722ee48bc1248157217a0f542098035080e163c8fb852908e21e545aa88d121ba155c477895500c21b945978cab1ed500d68bd8017011a00848bb87dd245e42f41ce918d012209b415082a30b1e014c3aa82e90e061c3c3a885eb01ce19540e18cf8804f10b40078011001600340c8842d001e0044005802122f6055c2ca837d002e2f5c8bb808d004e47dc2649222804f02341be8c4924460c8c8ba4021801a46dc0c8400da52e016422084752106491c2bc826d001a095c807807d00420634081908723e60dbc9a491f5004e1af428d80d2804f19241584021a4ba006412b807d08ea110408080212606022435986a50a46078a006c0a508ea09b412e84410af20164923908326064a5c85e803307aa003401a8053031a47d4173800702c608d470182b1004e09244bb405382ae48bc091858f05460712013d0851e35003623a826d04ba11042bc9297217a00cc1ea8413073a014c006805b03ae06cc00380270751016e981815703a1003623a826d08820164923908300ca00340c6402791a22454013908480a711d4136803580b2036a010c6bd2679003617381628017026c0058011001e0294006824904a634940378009071a36dc1ea81210846104c85d9013119235ec09284e724f23532006d22f1a49002e04d842d001e00442a5900f02ae237403e915708e209243ca8b5511a2155c04d800b1af62554090400b82ae455c46e873d0afa13a422180dd22f200340054011801e11242168035014a02cc008807b01ca0084029805b21da01bc110855d00d63a4474180691b7501ae1ea82471c29016e052807b00660f54209838d0d4e016c03a866921da01bc33c81c911921b541d4804d0b66001c0568e1104ae0cac984813080b703941ea806d21da016c72b8e511b6a01a691e81430401016e1ea806d21da15741238dea80a7029403d80e50066) (q (ReplayFast.packedGroup 6 0x9c710405ba5323772029c053012e372a029c00f217a378c00580f11c5a40949778e23017238aa022c0451e89014604c8dfc804f470493b8e1d1c3202846f640159c6a0f2c028400b812e005400380050102162c005900f1afa055c736806b004e014c263845e80a71f54293402781e606f2005c099085a005400280810016075402986a7000e006c2c591c121b24a6412b923d08ba009c3e1919d00da1ebc291885f227e17a426a871701564872029c01501e2001c76e900f0265008e19580231e95005604b8007000a003c040801500a603c4008811c80a7003c0788f08802b0264040800f0d4e01240038005002a3b14758825704d24a6c92e8f030032014c1f6845b238240846f4919d1e96156c785802303da38f2029c00f0102026400a80051d8a001c3dd8ef125363c0c12b8eb10d4e3c1401281850f86165c78540158d4e001c00a8004806749dc002400b8016438c01990bd001e045a019d0bd23aa0442005c03325360294029800f001601ea019c00f0066029403d80530017403c0054053812e01f2019c0090066026479b403380664a64019800f1e66210c2cc80528067003c01980d680a7027474e40338066046c04b80991d263cd481292ef02ae3cbc7a2806b1e3e061403040459bba09046ef4039a0be3e5c83180a1209d009692e801904ae4a6c85e806d22fe088c01c82ab22260c6487c82f7004900e694d8053050a0d34012c265070605042cb80c48047449c3c381410cc64ad415682b104064b5a007c097001e0094022800700720014812815301a2197c20e807100460e3486288c925d201ba011c07100b642f404c802280b701c47ff841d01724cac97b4023883a3f140118fbe8073011401c800501e203448054039800a4094078841907ae026400d90bd000e03e480c80391f19014601c8df6808b001407884fd010200440994025801e054c04c8025000e049c00d806f000a409407884df086242f47a2841d00e240f480a865f071e23a444790291f11009600280f109fa0056040801b00234bbc87185992472095c22e919d0f861cec8ae87b5002a01747f5400f81e20014007805100b610d4008803f0049004603480110162001402d8163008a10740828799010a018202dc05b002201a404c83d11d8101a6008800f01b5016e008800f01b6058c022801101323b042e68ea880a30044022800f02c600141e383e707c2014475f8ee100d23ba2028c0db086601c428188d7166a0264760401182c601140078005000242f400883e707c202dc0098ed100a2040c76c40139dc24a4474b4011800a42f4022867b001e058c0789263234e01bc0088435013e004c02d8083807e033a02dc65f083a19ec77781d707123ba43e08ab10121004e00290bd0002197c20e867b071a0e7411c81748023001485e800100de197c20e8013071a0e7409a80af002202da009c06f0cbe107403880131dea3ba478c8cd30275004e8da90bd0026016c7704013a17a19ec03784df083a00fc1d990d50b660924009813c808b001c02287bb0009011604c800f02c600140228ec11dea000485e9239247a4a6c12b80b71d323b840a18ef30b7e137c0cd862d0129011604c800f02c603c400280831d920f442f9804521c603fa022cec9007e0f9c1d98045251a08cc749821b169d020e0078163000a000485e9239247a4a6c06380b702863b3c024843300e2106408183cd08f63c3402683f109be23240cf884911aa334c29a83b50d5e022a007c0990106003c00283ed02e1020e0078173000a0fb404185b3128a02fc04c8e930b823afa05fc00f017e0372041c00f017e03740b18005204201843cc8082801f02fc0b9800507da058c0008e792042469c037800f071a0e7420c80070cbe04d40bac0af126a23246648174826b10641c6865f0b8202bc74c8dbd119204d2007c00f0b662514767400f800e46d420e84df0866020c7538ef7071e003c75d408388661074731893511c2238c04140bf82e600141f68163086603c404085d7203602640bb82692042116c73c845f0812156c0bc8001247a095c92e832b02861a8401685b30f2a05f477380bf1b9905f626f8005247a050c12b80011d9e025416283cd1b8d05e609f86691d7e3b1c749827f00c23b0420c84df03961f041e6839103fe2dda0bbc00520423aec04c80052036175c73c8ea91d5a3abc000923d079a36fc0a181af1d6505d6777886b1ba905ce85e813282e3469c763416381e23b7209fc38d071e3b82082c10502c504ee482893519920ebc1d64083827e020c09d416f8db64c3a0b5c34d06b6209209dc65f0275058e2dc8e4c82ab170443540218866008404541539afa00120a7ce7f1cfa397473d90bd0172391a0a6c2bf19c504fe26f8918817f11ec43591d9017d04f674c8ea31d4e3a7c1c7865f012104ee36690ce826b0f3402641239ed23d6c7b181bb1e89043632f86cb0375041e1f6907c82073b7c1e58134801f093c00740f1800a4bec019407982b601e2077c7e30802043204dcffd01dd00ce099809b006503be871866f009610e4069816f0d3a03bc58286a2813700040024091815e048a019c09100960334048804b113200cc048813d01e100ce048813b0066024402580970132038c0738b050f760fb42cc858b020e3702019c09100962264048804b013600cc04b809901c6) (ReplayFast.packedGroup 6 0x14e0008116807f00fc06390bd003500fe05180098012014c01f91ad012d014e04b8009002a46b407e803d00a60264063838d083a0554037932501e5014e87681168013014c0048073002a014c08684e3083a197c05f80b7000242f41c6811d00b2052423d8155042623243cc85b7018a40ec0424009803642f4004902525de05b2039c01500a613f406881508063107403980310139054605f80cf800225a2039d0d5049200fc1f48941190a16cc2388ff302c5014e0868053012e027400a84e300e6107497b9025013d014e00a841d021a025c07984e307da40948108587013e01840fe806e802b03fc029865f253200540a8815702b2033c1f68171011a041c05f811b071a106c63591a7010d05c600a8157025f028c04b40cf802a055c94c80530036172c02980150036055c06780a300b9033e09780f2802b4a640b880530cbe385c00a808d0206033c36591cd007a19fa00ad29902e205d40b88e1702ee092461d801482ef01fc917803d014601620bad225019505ce051808c80a7014c0b8c0ff24ee385c0b6c09f01720272029c16d217a032c02892771c2e4cec029416da53203fa01ac419071a00d20b2c7092659058e20e91b10a1902a626f85610151057e0e781f08017002c616414f8016368a0a0c00b1b2904fe0058d88827b002c6b4413b801634ca09ac00b1ac504ce0058c24825b002c689412b8016343a093c00b1a11048e0058d0a823b002c67d411b8016340208bc00b1a0504460058d7a821b002c68b410780163452082c00b1a31040e0058d6681ff002c6b940f380163532078c00b1a9d03760058d5281b7002c68340d780163642067c00b1a71032e0058d3c818f002c69d40c5801634da05fc00b1a4502de0058d268163002c6d040af80163412056c00b1a1902ae0058d10814b002c6b540a1801634d203bc00b00ed027e0058d6e813b002c6bb4099801635b204bc00b1a4902560058d8c8123002c6c5408d80163572045c00b19fd02260058d92810f002c6b24085801634ba041c00b1b4d02060058d8480fb002c6d4407b801636aa03ac00b1afd01c60058d2880d7002c6cb4069801636ba032c00b1b0d01760058d3080b7002c6a340598016347a029c00b1a7d01460058d428093002c6d640458016360a020c00b184500e60058c34805b002c61940278016306a010c42f0db606a200fc7c1085e159c636401386a6024a007c01f0081002e04c801300de00142a2801301e2003c00580891fd241ec85e857f1ece469c92a805b020d002e04b8005004242f4009800b001e009c7818f6325de409483c80b920cd009e85e800f086e15fc816886324aa40ac00780531eb6002c007824100c90086009800b001e3b147f18587204a10dc98c83ed1fa23f0c1208fe48027026400990d90026008400090ed001e04b2010c021001e004c876808680434364009c045002607940024015a44a3d12009c133000a0114010859108be0f1c2bd8435080e42f400a8431001603c433d92992382025c0138e3d027e075c009841b006e0ea4464920924bd004e00580130091009e0ab8bd7098e149a010c045000a14bc005867b01020084013839d026642f40f2818b02f600b42c591c11c060e2459181a503462c5c89f8ace805b008400580f12412008471e817b000a011409990bd050e005401380370016106c1c6843101e24cc492f8edd00c203e40a189351192162c36685c100b1009e016803900420114002852f01e2020485e858b253239b48e08f591d2e3d5c0c58026807301140028e1703aa008402280050a5e002c040858b253249dc736818b009200e40138012809303c404b8eec8073002c33d8038804f05940788026805b02640028045253212f4010c045004200b487b80f1201500b60108049000a01148bd802d02ae475487b85930862002c078867b083601447b690251eba0f3422e92ef0faa47dc7a283891c0602b423886df17d6300c29983f080a30114002922f0492055c2c9800b08ba117c20383c71cc21e540af8665004203c47c64021808a0014917824902ae164c005865f0042014422e845f26160f1c3ca815e80a30014038804502ae002c218802100ea4754122402181320014812804523aa43dc005802125de01447a28f231e9a0f442e64021800a02048128049008a45ec00c815721ee164c297800b01e219ec0308fbf0f821b340868fc707da46f442991f71cc212248b0900126ce097c0104051800a02048128049008a43dc00580f10cf64bbc6db814f007205b43e086cd004209a45ce80b91f2101160998005001603c400790bd008a021493183e700a2016c7b38f5b04823d4202dc0f1001e40bc029c00b001e02e48084051a042003c8154045812e003c76a800f000a025c297804525de40aa022d0bd001603c433d800f0c2201147b380cb1d3a197c8128122808b03c4007902f0016184485e867b001e197c05c86cb008a40941f0842701063b92022c00f2021009e2b3852f117e4d4489681e9162a16bc3fd8b26802b014404c8015217a4754095401580a2001494c800b01e200540228de6802b0144002802708620052013d299004e016a028c00f00a2003c029808c808b162c8e092770089005600a858b2382002c03880971b8638440ab8074802b002c20d80f10b1649dc8e080151c4d009e2c5800b01e2)))) (q (q (ReplayFast.packedGroup 6 0xbc02780370a1a144c0a180c3244a032c28280f0806f00b400a8035010200cc03a838f0852004409f841d09be241493c80f0806b00cc00a8003006a048c044813101060f2c02688d10aae004403e85b9000a106458280e100f500d626f803501b610a4008812b000a1064582812d0f3200dc7fe80ac806f0044095838d0b721b7c090808a806b0014008847b006a050401b83c7009a059c4678071217e25b41d6806a806f42840024035806e001400883cd024a2c1423d8167018a045409d4015802a00ce001811f000900560168015008a049c06b80330022053c86288d110f600d409a90bd00a2040406e4035806e093406e4033802a000c0028ffd016100b600283e7004b42840014015802a4a6400240158022009400a80051c02025a00ac4fd000a044400a8006804b0014012858b09fa117421c8011022200540954025800a21a400880250066043c27e8005022200b485e801500b613ac04f402d8222004427e80051c2e0054024402580220264002802d004a3ff4051813d010e040c0f290c510ce041a012c111000a13f400a8024805b1514002402b80de054c04b4027814604ea001c111000600440034025814604f2011c43b01a5004e033818100250086808902f01723d0200fc43b005500762cb806280174a6c005843925a2008400f801d050e002c21c87190e2a1c2c17682eb05c2018c8eb845b160a1eec11b83e709961f6c1c3860b206a19bc3d885e30192070c67b4021803a002c21c92d10146009a00fcffd00150076005871905da011c64a82bf026609d423a801d1ffa182a00ecc950016011c15f813304ea1c5417586c3160a1f6a005c00b00c60102005c2eb0e2a1f7c17085990b2e007c005802d004e00e43e0801d0266011c1438363070e05ba00fc05f003e00842cb859919ce0afc0518c728043162c2cc8021085a31946378c5f006a3152010c43b0146053464a82bf217a000463c8c4110c61eec0878cdd09d6335200fc05f0b32336c15f80a318cd007615f801d06c600fa00cc43b0022001421d84390222000c00340098022001402f8008801b0d6c01440098022002433980050876037c34e80090022001421d90e310c64572004c0050022475c002804b001235f4006801b21c6028c011400d802200346be82228013012c008800521c60064337840900de00c400f800909be1584051801b01f2000491e845b02860f1c01080251c0e402c08784eb0f763ffa012c419015208ac70a80f71bd50086803819f1c21002600f80090cde40bc8718f412056007c0008e0d021e13ac3dd9010803f01bc00890e30cde102400f8f41205e3b547c2902b1676018401081850036404491e928508b9007e337806f21c619c4204801f00360094011cecf1db20f5c011402588124b4200fc4df0022438c12b8001247a117422d80e92226050c3dd92d10ab6165c1e383e3003e067c012404b800a00642048862806307bc3ef835b012500967748eef1dc2302c776401f9baa373c6e98c0b1b8d006600280110876438c06980190e121c5c27b801f0036116c1e380310bd21a74351919b004900c68618010803f004421d80d30faa088a00cc0110876218c008843b08ba0044871843b01a6006400f8139046637a400d87d50afe165c26587d7070a01840f586db0dda40f200fc0110876095c22e869f0d42165c89340198022039c21d80d3003215fc27d4019802203d400d80e3078e10ec31c80d321c6039400f80190d3a44f4012c0a300473b3c74a8eab1daa085c76c401f8146316200cc0d9128e038c3dd83ed160a074c30580ea8023004400f8019004a19bc05d803101b2042c0258023012e01bc07f809926d6059a025c02500224bec00f403180620654025923d0011012e0128019018204240ad4031804a008c04b40258022044200cc0190022007c0128123000243b404380a3010900960128011019a007a012c011003e02ac00090ed014a028c05040198022007c00c80250122010c0554025803200940188011003e00040b980110086007a018c025003202bc91c80a30235009605d8011003e00c400c8011003e43b402180b6804702ec00892d1003d006600c811721b203fa00cc011003e008c05590ed00320282011c011003e02ec011802500634b4408e4025a1da025a011c0110032007e0258076803313f41ce852f0022045c00080190146029200cd27301350046002803104ae1a9c00c922f0021006600280310002045c018800504ae006441a85452482025c030806f003e043200cc0530062001485e92390046032c05b810f25361eec00c807509d60192011c09700a600c400290bd021e008c028929b0f76006406b84eb0161008e029810f000a00c491c8001217a095c353847b00b200643dd806d004a1f0c7a586a50f7e165c41e845b15fe1d0489f8ada803300140188001247a056c92e801904ae1a9c4319021080e008a02cd29b0009014e002805300630164018801b000a04bc353827f018e03cc10a824b04c22cdc977823280b34384018c01b000a00c412c92ef204a031c079809d016a027a01fc6db178900c604b80098146006a001c0050012028c00d865f002a00fc0018099205a03cc03784df00621e6403092f3013e02e4810809c800700fc0048015083a014c0a5810f08f6055400188cf00c242fc81d924500dd) (ReplayFast.packedGroup 5 0x10657e8002807f069c001401b8002006a01cc00122bd00de00090ee806b000413e403380020e12015c00104b500960008236803f0004119401d8126000a00bc003000207d4852815e8023000c02b8203213500360018169001a024a000c009000e000c002893b01aa000c00291d70006007485583c7000210ec008929b019e009401980172136023c12e815d2356222c436801f1c7a37146278ee4803f00cc00b8011019e007c01540338002004403c401f800600440678001253610ec84d808f04ba05748d58889111621e486e886d020200cc431801e8067313c0a290568057000470340258006093c0e5843b002222147c5825d0422426c157809300aa14c200ec003000210ec00e802510c637ca012c00300220084067801d087600944318f92804b0044010800308763e140128e4e8043475c001401d8006475c001821b0b76184400090ab00c613342ad83c7217a19ec21d80e900224a6c0678389004200740878db51bde37c46f681472176165c46781131bf10076001861100222b8c56886cb046a007488c8acf0a863eaa010ce3d1b7e3ac41238eac803f36e474281551cf90076173923e80230014001801d000610ec4318579002240ac001803b07c210ec2bc802b003e218c85e8011006a117401b80208023004c008402980c6000a009c01d00050046001843b0026218c85e84fd002200d4004802b01d20a1c01491b50f6e00e401d83e108ba00dc265860d0066380c0768bfd1736301460386a9068a1df430d87eb014d00ce001803b087600ac004845d099613f43db8011005202cc001843b10c613f4008800900724bf40728033200d00ee85580028073000c21d8863217a00bc1c44037800610ec074929704ea024c980860b0e2219d42fd40358012001a019c003005e18440058009005610ec0748001217a116c03180290f7603ec3db8383071212cc25f84cb05d20c643a381c3017a183413a931e805f017c001402d800601540bf808e8057000c21d82710302024a013d2250006054c00f815a804b116c094845c802b028c0eb4011803e000e002800307da0092001c02f09fa00540028003004e01a4008800121da0124081805d0f3215b41b187b7070a2eb42bf808324e604140c58161163d009e019802d0022000c030802b027a005487680268057005401d802f08321e642dc86df218a23444678557217e0fd4124807f02860fec077802a806700b400a80050086023400a8005008643b42e54003800a165c6448002805f03fc86c8014805b00140008015800a4a6c0168035010200cc03a8429071e005426f80af00060014008813f160a107404a855f0f32)) (q (ReplayFast.packedGroup 3 0x12b47ba80310e6a178c2d38023026e007400582e30eea165c0b5400b8032007401f802f0e6a178c2d3875100160bec01a8771023100c60218047006200ca001c019244a056c016802721c200dc020804515ce004401c80028083009c00c922502b600b401b8041008600a4265803a80870064001c003001a02ca020c03d003201040198043160a005a01bc03d0f76438c00c80df0bda1edc3dc8597160a1d94384873f095a005c26a8011006d000e2cb8b050006208a018c59709a9000e00c80030f1213e401140038062000a000c00103e2000a011c0230005012649d8002808f00048c7404580020b52021c00114d5) (q (ReplayFast.packedGroup 2 0xec1f68049000201240178003071200ac00d821d003e005459c40038492438400d8251000d000687090e3007a000c86c80010032004c94d800d006600a401d84cb0165000600c80df0bda1edc57a87b9160a1cfc00b8011004a003c00040038042438c912802f004e000c0da801902b600b43dd802f02ca) (ReplayFast.packedGroup 0 0x9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34493 : (runProg 6 (evenMask 217) (s34493,get4 s34493 0) p34493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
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
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h30 h68 h70 h85 h94 h102 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s34493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3280,(R (R Z7689 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),(R Z4356 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),(R Z5858 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2627,Z7235,Z2627,Z2627⟩⟩,⟨⟨Z300,Z3512,Z7849,Z300⟩,⟨(R Z1198 u85 85),Z4596,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2141 u44 44),(R Z6402 u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2760,Z7365,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z555 91),Z3722,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),Z5236,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2332,Z7041,Z2332,Z2332⟩,⟨(R u57 Z2929 57),Z7466,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z764,Z3886,Z764,Z764⟩,⟨(R Z1654 u94 94),(R Z5604 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2467 108),Z7129,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7579 u30 30) u85 85) u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3312 u120 120),(R (R Z7708 u30 30) u94 94),(R u65 Z26 65)⟩,⟨Z1016,Z4416,Z1016,Z1016⟩,⟨(R u37 Z1959 37),Z6122,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2655,Z7255,Z2655,Z2655⟩⟩,⟨⟨(R u8 Z363 8),Z3566,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1228,(R Z4660 u120 120),Z1228,Z1228⟩,⟨(R u108 Z2197 108),Z6470,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7407,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3775,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1429 91),Z5279,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2371,(R Z7069 u85 85),Z2371,Z2371⟩,⟨(R u57 Z2948 57),(R (R (R Z7490 u30 30) u85 85) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4112,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1726,Z5706,Z1726,Z1726⟩,⟨(R u57 Z2490 57),Z7159,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3184 u30 30),(R Z7619 u85 85),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R (R Z7730 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z1065,Z4480,Z1065,Z1065⟩,⟨(R u101 Z1997 101),Z6194,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2676,Z7304,Z2676,Z2676⟩⟩,⟨⟨Z459,Z3616,Z459,Z459⟩,⟨Z1307,(R Z4716 u120 120),Z1307,Z1307⟩,⟨(R u108 Z2261 108),(R (R Z6511 u30 30) u94 94),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z2853 u120 120),Z7425,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3818,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1564 27),Z5360,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2407,Z7087,Z2407,Z2407⟩,⟨(R u121 Z2980 121),(R (R Z7516 u30 30) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4212,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1813,(R Z5747 u120 120),Z1813,Z1813⟩,⟨Z2560,Z7190,Z2560,Z2560⟩,⟨Z3219,Z7644,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3434,Z7766,(R u8 (R u4 Z146 4) 8)⟩,⟨Z1152,Z4547,Z1152,Z1152⟩,⟨(R u57 Z2067 57),Z6314,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u37 Z2706 37),Z7337,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z506,Z3663,Z506,Z506⟩,⟨(R u91 Z1378 91),Z5040,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2284 37),Z6560,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2871,Z7444,Z2871,Z2871⟩⟩,⟨⟨Z728,Z3861,Z728,Z728⟩,⟨Z1625,Z5406,Z1625,Z1625⟩,⟨Z2439,Z7110,Z2439,Z2439⟩,⟨(R Z3076 u44 44),Z7543,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z904,Z4272,Z904,Z904⟩,⟨(R u108 Z1849 108),Z5799,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2586,Z7207,Z2586,Z2586⟩,⟨Z3264,Z7665,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3284,(R (R Z7694 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z4372,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),(R Z5863 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2642,(R (R Z7239 u30 30) u94 94),Z2642,Z2642⟩⟩,⟨⟨Z319,Z3521,Z319,Z319⟩,⟨(R u8 Z1207 8),Z4616,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2155 108),(R (R (R Z6408 u30 30) u85 85) u94 94),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2768,Z7387,Z2768,Z2768⟩⟩,⟨⟨Z565,Z3745,Z565,Z565⟩,⟨(R u27 Z1400 27),Z5246,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,Z7047,Z2341,Z2341⟩,⟨(R u121 Z2933 121),Z7477,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,⟨(R Z1658 u94 94),Z5635,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2471,Z7134,Z2471,Z2471⟩,⟨(R u121 Z3142 121),(R (R (R Z7584 u30 30) u85 85) u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3316 u120 120),(R (R Z7718 u30 30) u94 94),(R u65 Z33 65)⟩,⟨Z1028,Z4432,Z1028,Z1028⟩,⟨(R u37 Z1969 37),Z6138,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2659,Z7266,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z373 8),Z3572,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1248 u72 72),Z4676,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2205 108),Z6478,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2811,(R Z7411 u85 85),Z2811,Z2811⟩⟩,⟨⟨Z621,Z3783,Z621,Z621⟩,⟨Z1461,Z5296,Z1461,Z1461⟩,⟨(R Z2379 u102 102),Z7073,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2952 57),(R Z7500 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z804,Z4136,Z804,Z804⟩,⟨Z1735,(R Z5734 u120 120),Z1735,Z1735⟩,⟨(R u121 Z2523 121),Z7164,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3195,(R Z7623 u85 85),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3382,Z7737,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1095,(R Z4500 u120 120),Z1095,Z1095⟩,⟨Z2011,Z6246,Z2011,Z2011⟩,⟨Z2683,Z7314,Z2683,Z2683⟩⟩,⟨⟨Z472,Z3632,Z472,Z472⟩,⟨(R Z1330 u30 30),Z4728,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2265 108),(R (R Z6522 u30 30) u94 94),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z2857 u120 120),Z7430,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z678,Z3824,Z678,Z678⟩,⟨(R u27 Z1572 27),Z5370,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2418,Z7093,Z2418,Z2418⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7520 u30 30) u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4228,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1819,Z5751,Z1819,Z1819⟩,⟨Z2565,Z7194,Z2565,Z2565⟩,⟨Z3239,Z7649,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3443,Z7783,(R u8 (R u4 Z159 4) 8)⟩,⟨Z1164,Z4560,Z1164,Z1164⟩,⟨(R u121 Z2102 121),Z6334,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u37 Z2716 37),(R (R Z7343 u30 30) u94 94),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z510,Z3670,Z510,Z510⟩,⟨(R u91 Z1382 91),(R Z5053 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z6586,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2875,Z7449,Z2875,Z2875⟩⟩,⟨⟨Z737,Z3866,Z737,Z737⟩,⟨(R Z1629 u30 30),(R Z5414 u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2449,Z7115,Z2449,Z2449⟩,⟨Z3093,Z7556,Z3093,Z3093⟩⟩,⟨⟨Z920,Z4288,Z920,Z920⟩,⟨Z1856,(R Z5834 u120 120),Z1856,Z1856⟩,⟨Z2591,(R Z7215 u85 85),Z2591,Z2591⟩,⟨Z3268,Z7676,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3296,(R (R Z7699 u30 30) u94 94),(R u1 Z16 1)⟩,⟨Z989,Z4388,Z989,Z989⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z5871 u120 120),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2647,(R (R Z7244 u30 30) u94 94),Z2647,Z2647⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3536,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u8 Z1211 8),Z4632,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2168,(R Z6432 u85 85),Z2168,Z2168⟩,⟨Z2776,Z7395,Z2776,Z2776⟩⟩,⟨⟨(R u4 Z579 4),Z3752,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u91 Z1421 91),Z5255,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2352,Z7051,Z2352,Z2352⟩,⟨(R u121 Z2939 121),Z7481,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z775,Z4080,Z775,Z775⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5660,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2475,Z7139,Z2475,Z2475⟩,⟨(R u121 Z3150 121),(R Z7588 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3323,(R (R Z7722 u30 30) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1037,Z4448,Z1037,Z1037⟩,⟨(R u37 Z1973 37),Z6158,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2663,Z7285,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z411 1),Z3579,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4691,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2252 108),(R (R Z6498 u30 30) u94 94),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2824,(R Z7417 u85 85),Z2824,Z2824⟩⟩,⟨⟨Z643,Z3792,Z643,Z643⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5308 u120 120),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2383,Z7078,Z2383,Z2383⟩,⟨(R u57 Z2956 57),Z7504,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z813,Z4172,Z813,Z813⟩,⟨(R Z1760 u102 102),Z5738,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2537,Z7170,Z2537,Z2537⟩,⟨Z3205,(R (R Z7635 u30 30) u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3394,Z7744,(R u1 Z101 1)⟩,⟨Z1108,Z4516,Z1108,Z1108⟩,⟨(R u8 Z2030 8),Z6278,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2693,(R Z7323 u85 85),Z2693,Z2693⟩⟩,⟨⟨Z481,Z3639,Z481,Z481⟩,⟨(R Z1355 u94 94),Z4946,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2269 108),(R (R Z6531 u30 30) u94 94),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2863,(R (R Z7435 u30 30) u94 94),Z2863,Z2863⟩⟩,⟨⟨(R u70 Z706 70),Z3830,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1586 91),(R Z5378 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2430,(R Z7099 u85 85),Z2430,Z2430⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7525,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4244,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u4 Z1828 4),(R Z5775 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2573,Z7199,Z2573,Z2573⟩,⟨Z3246,Z7654,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3449,Z7810,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,Z4572,Z1182,Z1182⟩,⟨Z2117,Z6344,Z2117,Z2117⟩,⟨(R u101 Z2732 101),(R (R Z7348 u30 30) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3692,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z5220,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6658,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2879,Z7455,Z2879,Z2879⟩⟩,⟨⟨Z753,Z3876,Z753,Z753⟩,⟨Z1640,Z5537,Z1640,Z1640⟩,⟨(R Z2456 u44 44),(R (R Z7120 u30 30) u94 94),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u108 Z3097 108),(R Z7568 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z930,(R Z4300 u120 120),Z930,Z930⟩,⟨(R u37 Z1873 37),(R Z5848 u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2597,(R Z7222 u85 85),Z2597,Z2597⟩,⟨Z3272,Z7680,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,(R (R Z7703 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R u4 Z1003 4),Z4404,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 Z1910 37),Z6109,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2651,Z7248,Z2651,Z2651⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3545,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1219,Z4648,Z1219,Z1219⟩,⟨(R Z2191 u44 44),(R (R Z6452 u30 30) u94 94),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2784,Z7402,Z2784,Z2784⟩⟩,⟨⟨(R u108 Z595 108),Z3758,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1425 91),Z5263,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2359,Z7064,Z2359,Z2359⟩,⟨(R u121 Z2943 121),Z7485,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4096,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5695,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2479 108),Z7146,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3172,(R Z7599 u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,(R (R Z7726 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R Z1041 u68 68),Z4464,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1987 101),Z6186,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2667,Z7292,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z3594,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4704,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R (R Z6503 u30 30) u94 94),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2831,(R Z7421 u85 85),Z2831,Z2831⟩⟩,⟨⟨(R Z665 u69 69),Z3813,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1554 27),Z5321,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2401,Z7083,Z2401,Z2401⟩,⟨(R u121 Z2976 121),Z7510,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z822,Z4188,Z822,Z822⟩,⟨Z1773,Z5742,Z1773,Z1773⟩,⟨Z2553,Z7184,Z2553,Z2553⟩,⟨(R Z3209 u94 94),(R (R Z7640 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,Z7761,(R u65 Z127 65)⟩,⟨(R u70 Z1140 70),Z4532,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z6306 u30 30) u94 94),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R Z2698 u120 120),(R Z7330 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z497,Z3645,Z497,Z497⟩,⟨(R u27 Z1371 27),Z5011,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2274 108),Z6538,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2867,(R (R Z7440 u30 30) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z715 70),Z3854,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1596 91),Z5401,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2434,(R Z7105 u85 85),Z2434,Z2434⟩,⟨Z3052,Z7530,Z3052,Z3052⟩⟩,⟨⟨Z894,Z4256,Z894,Z894⟩,⟨(R u4 Z1837 4),Z5780,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2580,Z7203,Z2580,Z2580⟩,⟨Z3259,Z7658,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3491,Z7833,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1194,Z4584,Z1194,Z1194⟩,⟨Z2134,Z6362,Z2134,Z2134⟩,⟨(R Z2748 u85 85),(R (R Z7352 u30 30) u94 94),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z544 91),Z3715,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),(R Z5231 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z6700,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2885,Z7462,Z2885,Z2885⟩⟩,⟨⟨Z758,Z3882,Z758,Z758⟩,⟨Z1650,(R Z5568 u120 120),Z1650,Z1650⟩,⟨Z2463,(R (R Z7125 u30 30) u94 94),Z2463,Z2463⟩,⟨(R u57 Z3106 57),(R Z7575 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z936,Z4320,Z936,Z936⟩,⟨(R u37 Z1879 37),(R Z5853 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2621,(R Z7226 u85 85),Z2621,Z2621⟩,⟨Z3276,Z7685,Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3281,(R (R Z7691 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z4360,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1888 37),(R Z5859 u120 120),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2630,Z7236,Z2630,Z2630⟩⟩,⟨⟨(R u8 Z308 8),Z3515,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1199,Z4604,Z1199,Z1199⟩,⟨(R u108 Z2144 108),(R Z6404 u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2762,Z7368,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z557 91),Z3724,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z5241,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2335,(R (R Z7042 u30 30) u94 94),Z2335,Z2335⟩,⟨(R u121 Z2930 121),Z7474,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z765,Z3930,Z765,Z765⟩,⟨(R Z1655 u94 94),Z5606,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2468 108),Z7131,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7580 u30 30) u85 85) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3313,(R (R Z7709 u30 30) u94 94),(R u65 Z27 65)⟩,⟨Z1019,Z4420,Z1019,Z1019⟩,⟨(R u37 Z1960 37),(R (R Z6126 u30 30) u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2656,Z7259,Z2656,Z2656⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3568,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1229,Z4664,Z1229,Z1229⟩,⟨(R u108 Z2198 108),Z6472,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z2804 u102 102),Z7408,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u108 Z610 108),Z3776,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1430 91),Z5292,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,Z7070,Z2374,Z2374⟩,⟨(R u57 Z2949 57),(R Z7491 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4116,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R u57 Z2499 57),Z7160,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3186,(R Z7620 u85 85),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R (R Z7731 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z1066,Z4488,Z1066,Z1066⟩,⟨(R u101 Z1998 101),Z6218,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2677,Z7308,Z2677,Z2677⟩⟩,⟨⟨Z466,Z3617,Z466,Z466⟩,⟨Z1321,(R Z4717 u120 120),Z1321,Z1321⟩,⟨(R u108 Z2262 108),(R (R Z6512 u30 30) u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z2854 u120 120),Z7426,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z671,Z3820,Z671,Z671⟩,⟨(R u27 Z1565 27),Z5367,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2408,Z7089,Z2408,Z2408⟩,⟨(R u121 Z2981 121),(R (R Z7517 u30 30) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4216,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1814,(R Z5748 u120 120),Z1814,Z1814⟩,⟨Z2562,(R (R Z7191 u30 30) u94 94),Z2562,Z2562⟩,⟨Z3221,Z7646,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3437,Z7767,(R u8 (R u4 Z147 4) 8)⟩,⟨Z1158,Z4548,Z1158,Z1158⟩,⟨(R u57 Z2076 57),Z6318,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u37 Z2708 37),Z7338,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z507,Z3665,Z507,Z507⟩,⟨(R u91 Z1379 91),(R Z5043 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),Z6562,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2872,Z7445,Z2872,Z2872⟩⟩,⟨⟨Z731,Z3862,Z731,Z731⟩,⟨Z1626,(R Z5408 u120 120),Z1626,Z1626⟩,⟨Z2443,Z7112,Z2443,Z2443⟩,⟨(R Z3077 u44 44),Z7552,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z906,Z4276,Z906,Z906⟩,⟨Z1850,(R Z5803 u120 120),Z1850,Z1850⟩,⟨Z2588,Z7209,Z2588,Z2588⟩,⟨Z3265,Z7673,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R (R Z7695 u30 30) u94 94),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z4376,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),(R Z5865 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2644,(R (R Z7240 u30 30) u94 94),Z2644,Z2644⟩⟩,⟨⟨Z326,Z3522,Z326,Z326⟩,⟨Z1208,Z4620,Z1208,Z1208⟩,⟨(R u108 Z2156 108),(R Z6410 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2771,Z7388,Z2771,Z2771⟩⟩,⟨⟨Z566,Z3746,Z566,Z566⟩,⟨(R u27 Z1401 27),Z5251,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,Z7048,Z2348,Z2348⟩,⟨(R u121 Z2934 121),Z7478,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z772,Z4068,Z772,Z772⟩,⟨Z1659,(R Z5639 u120 120),Z1659,Z1659⟩,⟨(R u108 Z2472 108),Z7135,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7585 u30 30) u85 85) u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R Z7719 u30 30) u94 94),(R (R u65 Z34 65) u69 69)⟩,⟨Z1030,Z4436,Z1030,Z1030⟩,⟨(R u37 Z1970 37),Z6146,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2660,Z7279,Z2660,Z2660⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3574,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4680 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2207,Z6490,Z2207,Z2207⟩,⟨Z2813,(R (R (R Z7412 u30 30) u85 85) u94 94),Z2813,Z2813⟩⟩,⟨⟨Z637,Z3784,Z637,Z637⟩,⟨Z1467,Z5297,Z1467,Z1467⟩,⟨(R Z2380 u102 102),Z7074,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2953 57),(R (R Z7501 u30 30) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z806,Z4140,Z806,Z806⟩,⟨Z1737,Z5735,Z1737,Z1737⟩,⟨(R u121 Z2525 121),Z7166,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3196,(R Z7625 u85 85),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3384,Z7738,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1096,Z4504,Z1096,Z1096⟩,⟨(R u8 Z2020 8),Z6248,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2687,Z7318,Z2687,Z2687⟩⟩,⟨⟨Z475,Z3633,Z475,Z475⟩,⟨Z1331,Z4732,Z1331,Z1331⟩,⟨(R u108 Z2266 108),(R (R Z6524 u30 30) u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2860,Z7431,Z2860,Z2860⟩⟩,⟨⟨Z684,Z3825,Z684,Z684⟩,⟨(R u91 Z1580 91),Z5371,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2420,(R Z7095 u85 85),Z2420,Z2420⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7521 u30 30) u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4232,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1821,Z5752,Z1821,Z1821⟩,⟨Z2567,Z7196,Z2567,Z2567⟩,⟨Z3240,Z7650,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3445,Z7785,(R u8 (R u4 Z160 4) 8)⟩,⟨Z1173,Z4561,Z1173,Z1173⟩,⟨(R u121 Z2106 121),Z6338,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u37 Z2719 37),(R (R Z7344 u30 30) u94 94),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z511,Z3689,Z511,Z511⟩,⟨(R u91 Z1383 91),Z5056,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z6614,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2876,Z7450,Z2876,Z2876⟩⟩,⟨⟨Z738,Z3868,Z738,Z738⟩,⟨(R Z1630 u30 30),(R Z5505 u120 120),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2450,Z7116,Z2450,Z2450⟩,⟨(R u108 Z3094 108),Z7559,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z922,Z4292,Z922,Z922⟩,⟨(R u108 Z1858 108),(R Z5839 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2592,(R (R (R Z7216 u30 30) u85 85) u94 94),Z2592,Z2592⟩,⟨Z3269,Z7677,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3297,(R (R Z7700 u30 30) u94 94),(R u1 Z17 1)⟩,⟨(R u4 Z992 4),Z4392,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 Z1906 37),Z5872,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2648,(R (R Z7245 u30 30) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3539,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u8 Z1215 8),(R Z4636 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2170,(R (R Z6449 u30 30) u94 94),Z2170,Z2170⟩,⟨Z2777,Z7399,Z2777,Z2777⟩⟩,⟨⟨(R u4 Z582 4),Z3754,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u91 Z1422 91),Z5257,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2353,Z7052,Z2353,Z2353⟩,⟨(R u121 Z2940 121),Z7482,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z776,Z4084,Z776,Z776⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5684,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2476,Z7140,Z2476,Z2476⟩,⟨Z3155,(R Z7593 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3325,(R (R Z7723 u30 30) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1038 u68 68),Z4452,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1974 37),Z6162,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2664,Z7287,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z417 1),Z3589,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4692,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R (R Z6500 u30 30) u94 94),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2827,(R Z7418 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z645,Z3799,Z645,Z645⟩,⟨(R Z1496 u94 94),(R Z5309 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2388,Z7079,Z2388,Z2388⟩,⟨(R u121 Z2973 121),Z7506,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z815,(R Z4176 u120 120),Z815,Z815⟩,⟨(R Z1761 u102 102),(R Z5739 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2541,Z7171,Z2541,Z2541⟩,⟨(R Z3206 u94 94),(R (R Z7637 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,Z7745,(R u1 Z103 1)⟩,⟨(R u70 Z1133 70),Z4520,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u8 Z2031 8),Z6294,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R Z2694 u120 120),(R Z7326 u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z482,Z3641,Z482,Z482⟩,⟨(R Z1356 u94 94),Z4968,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2270 108),(R (R Z6532 u30 30) u94 94),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2864,(R (R Z7436 u30 30) u94 94),Z2864,Z2864⟩⟩,⟨⟨(R u70 Z708 70),Z3833,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1590 91),Z5379,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,(R Z7101 u85 85),Z2431,Z2431⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7526,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4247,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1830,Z5776,Z1830,Z1830⟩,⟨Z2574,Z7200,Z2574,Z2574⟩,⟨Z3247,Z7655,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3470,Z7812,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1183,(R Z4573 u120 120),Z1183,Z1183⟩,⟨Z2122,Z6346,Z2122,Z2122⟩,⟨(R u101 Z2734 101),(R (R Z7349 u30 30) u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3694,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1388 91),Z5223,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z6674,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2880,Z7456,Z2880,Z2880⟩⟩,⟨⟨Z754,Z3879,Z754,Z754⟩,⟨Z1641,(R Z5538 u120 120),Z1641,Z1641⟩,⟨(R Z2457 u44 44),(R (R Z7122 u30 30) u94 94),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u108 Z3098 108),(R Z7570 u85 85),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z932,Z4304,Z932,Z932⟩,⟨(R u37 Z1875 37),(R Z5849 u120 120),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2600,(R Z7223 u85 85),Z2600,Z2600⟩,⟨Z3273,Z7681,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,(R (R Z7704 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z1005 4),(R Z4408 u120 120),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u37 Z1911 37),Z6110,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2652,Z7249,Z2652,Z2652⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3546,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u8 Z1220 8),Z4652,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2193 u44 44),Z6454,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2797,Z7403,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z598 108),Z3762,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1426 91),(R Z5264 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2365,Z7065,Z2365,Z2365⟩,⟨(R u121 Z2945 121),Z7486,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4104,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5696,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2480 108),Z7148,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3175,(R Z7600 u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,(R (R Z7727 u30 30) u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1044,Z4468,Z1044,Z1044⟩,⟨(R u101 Z1988 101),Z6188,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2670,(R Z7294 u85 85),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4708,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),(R (R Z6504 u30 30) u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2843,(R Z7422 u85 85),Z2843,Z2843⟩⟩,⟨⟨(R Z666 u69 69),Z3814,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1558 27),Z5341,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2403,(R (R Z7084 u30 30) u94 94),Z2403,Z2403⟩,⟨(R u121 Z2977 121),(R (R Z7512 u30 30) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4192,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1787,(R Z5743 u120 120),Z1787,Z1787⟩,⟨Z2554,Z7186,Z2554,Z2554⟩,⟨(R Z3210 u94 94),(R (R Z7641 u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3420,Z7763,(R u65 Z129 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4536,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R Z6307 u30 30) u94 94),(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R (R Z2060 u72 72) u102 102) u120 120)⟩,⟨(R Z2699 u120 120),(R (R Z7332 u30 30) u94 94),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z498,Z3649,Z498,Z498⟩,⟨(R u27 Z1372 27),Z5024,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2275 108),Z6550,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2868,(R (R Z7441 u30 30) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R Z720 u94 94),Z3858,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1597 91),Z5403,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,(R (R Z7107 u30 30) u94 94),Z2435,Z2435⟩,⟨(R Z3073 u44 44),Z7533,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z896,Z4260,Z896,Z896⟩,⟨Z1845,(R Z5783 u120 120),Z1845,Z1845⟩,⟨Z2583,(R (R Z7204 u30 30) u94 94),Z2583,Z2583⟩,⟨Z3260,Z7662,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3495,Z7835,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1195 u85 85),Z4588,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2135,Z6364,Z2135,Z2135⟩,⟨Z2753,Z7353,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z548 91),Z3716,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z5233,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,Z7038,Z2325,Z2325⟩,⟨(R u57 Z2915 57),Z7463,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z759,Z3883,Z759,Z759⟩,⟨Z1651,Z5575,Z1651,Z1651⟩,⟨Z2464,(R (R Z7126 u30 30) u94 94),Z2464,Z2464⟩,⟨(R u57 Z3112 57),(R Z7576 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4328,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5854,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2623,(R (R Z7227 u30 30) u94 94),Z2623,Z2623⟩,⟨Z3277,Z7686,Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3282,(R (R Z7692 u30 30) u94 94),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),Z4364,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z5860,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2632,Z7237,Z2632,Z2632⟩⟩,⟨⟨(R u8 Z309 8),Z3517,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1200 u85 85),(R Z4608 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2145 108),(R (R (R Z6405 u30 30) u85 85) u94 94),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2764,Z7384,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z558 91),Z3742,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z5242,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2339,Z7043,Z2339,Z2339⟩,⟨(R u121 Z2931 121),Z7475,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z768,Z4052,Z768,Z768⟩,⟨(R Z1656 u94 94),Z5610,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2469,Z7132,Z2469,Z2469⟩,⟨(R u121 Z3137 121),(R (R (R Z7582 u30 30) u85 85) u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3314 u120 120),(R (R Z7710 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z1022,Z4424,Z1022,Z1022⟩,⟨(R u37 Z1961 37),Z6130,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2657,Z7260,Z2657,Z2657⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3569,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1232,Z4668,Z1232,Z1232⟩,⟨(R u108 Z2201 108),Z6474,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7409,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3780,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1446,(R Z5294 u120 120),Z1446,Z1446⟩,⟨(R Z2376 u102 102),(R (R Z7071 u30 30) u94 94),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2950 57),(R Z7495 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4120,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1733,Z5715,Z1733,Z1733⟩,⟨(R u121 Z2516 121),Z7161,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3187,(R Z7621 u85 85),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,(R (R Z7732 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z1067,Z4492,Z1067,Z1067⟩,⟨(R u101 Z1999 101),Z6226,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2681,(R (R Z7309 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z469,Z3619,Z469,Z469⟩,⟨Z1327,(R Z4720 u120 120),Z1327,Z1327⟩,⟨(R u108 Z2263 108),(R (R Z6514 u30 30) u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z2855 u120 120),Z7428,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z672,Z3822,Z672,Z672⟩,⟨(R u27 Z1566 27),Z5368,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2412,Z7091,Z2412,Z2412⟩,⟨(R u121 Z2982 121),(R (R Z7518 u30 30) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4220,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1817,(R Z5749 u120 120),Z1817,Z1817⟩,⟨Z2563,Z7192,Z2563,Z2563⟩,⟨Z3233,Z7647,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3439,Z7772,(R u8 (R u4 Z148 4) 8)⟩,⟨Z1161,Z4552,Z1161,Z1161⟩,⟨(R u121 Z2093 121),Z6326,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u37 Z2710 37),Z7340,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z508,Z3666,Z508,Z508⟩,⟨(R u91 Z1380 91),Z5045,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),Z6564,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2873,Z7447,Z2873,Z2873⟩⟩,⟨⟨Z733,Z3863,Z733,Z733⟩,⟨(R Z1627 u30 30),Z5409,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2444,Z7113,Z2444,Z2444⟩,⟨(R u108 Z3090 108),Z7554,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z908,Z4280,Z908,Z908⟩,⟨(R u108 Z1852 108),(R Z5813 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2589,Z7210,Z2589,Z2589⟩,⟨Z3266,Z7674,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3293,(R (R Z7696 u30 30) u94 94),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z4380,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),(R Z5869 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2645,(R (R Z7242 u30 30) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3524,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u8 Z1209 8),Z4624,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2157 108),(R Z6418 u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2774,Z7390,Z2774,Z2774⟩⟩,⟨⟨(R u4 Z567 4),Z3747,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u27 Z1403 27),Z5252,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2350,Z7049,Z2350,Z2350⟩,⟨(R u121 Z2935 121),Z7479,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z773,Z4072,Z773,Z773⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5647 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2473 108),Z7136,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7586 u30 30) u85 85) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R (R Z7720 u30 30) u94 94),Z35⟩,⟨Z1033,Z4440,Z1033,Z1033⟩,⟨(R u37 Z1971 37),Z6150,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2661,Z7281,Z2661,Z2661⟩⟩,⟨⟨Z406,Z3575,Z406,Z406⟩,⟨(R (R Z1251 u72 72) u120 120),Z4684,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2222,(R (R Z6494 u30 30) u94 94),Z2222,Z2222⟩,⟨Z2815,(R Z7413 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z640,Z3786,Z640,Z640⟩,⟨(R Z1469 u30 30),(R Z5299 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2381 u102 102),Z7076,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2954 57),Z7502,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z807,Z4148,Z807,Z807⟩,⟨Z1752,Z5736,Z1752,Z1752⟩,⟨(R u121 Z2529 121),Z7167,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3198,(R (R Z7633 u30 30) u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3388,Z7739,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,Z4508,Z1099,Z1099⟩,⟨(R u8 Z2021 8),(R (R Z6250 u30 30) u94 94),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2688,(R Z7320 u85 85),Z2688,Z2688⟩⟩,⟨⟨Z478,Z3635,Z478,Z478⟩,⟨Z1347,Z4920,Z1347,Z1347⟩,⟨(R u108 Z2267 108),(R (R Z6529 u30 30) u94 94),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2861,Z7432,Z2861,Z2861⟩⟩,⟨⟨(R u70 Z699 70),Z3828,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1584 91),Z5376,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2427,(R (R (R Z7096 u30 30) u85 85) u94 94),Z2427,Z2427⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7522,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4236,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u4 Z1822 4),(R Z5770 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2568,Z7197,Z2568,Z2568⟩,⟨Z3241,Z7651,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3446,Z7789,(R u4 Z161 4)⟩,⟨Z1180,Z4564,Z1180,Z1180⟩,⟨(R u121 Z2109 121),Z6340,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u37 Z2720 37),(R (R Z7345 u30 30) u94 94),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z512,Z3690,Z512,Z512⟩,⟨(R u91 Z1384 91),Z5196,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),Z6618,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2877,Z7451,Z2877,Z2877⟩⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,⟨Z1631,Z5529,Z1631,Z1631⟩,⟨Z2451,(R (R Z7118 u30 30) u94 94),Z2451,Z2451⟩,⟨(R u108 Z3095 108),Z7566,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z924,Z4296,Z924,Z924⟩,⟨(R u108 Z1861 108),Z5841,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2593,(R Z7217 u85 85),Z2593,Z2593⟩,⟨Z3270,Z7678,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3300,(R (R Z7701 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u4 Z1001 4),Z4396,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1907 37),Z6102,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2649,(R (R Z7246 u30 30) u94 94),Z2649,Z2649⟩⟩,⟨⟨(R Z352 u69 69),Z3540,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u8 Z1217 8),Z4640,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2181,(R (R Z6450 u30 30) u94 94),Z2181,Z2181⟩,⟨Z2778,(R (R Z7400 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z588 u44 44),Z3756,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1423 91),Z5261,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2354,Z7056,Z2354,Z2354⟩,⟨(R u121 Z2941 121),Z7483,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z777,Z4088,Z777,Z777⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5689 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2477,Z7142,Z2477,Z2477⟩,⟨Z3158,(R Z7595 u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R (R Z7724 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R Z1039 u68 68),(R Z4456 u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1985 101),Z6166,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2665,Z7288,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z434 65),Z3591,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4696 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R (R Z6501 u30 30) u94 94),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2829,(R Z7419 u85 85),Z2829,Z2829⟩⟩,⟨⟨Z647,Z3810,Z647,Z647⟩,⟨(R (R Z1498 u85 85) u94 94),Z5312,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2389,Z7080,Z2389,Z2389⟩,⟨(R u121 Z2974 121),Z7507,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z816,Z4180,Z816,Z816⟩,⟨(R Z1763 u102 102),Z5740,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2544,(R Z7175 u85 85),Z2544,Z2544⟩,⟨(R Z3207 u94 94),(R (R Z7638 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,Z7746,(R u65 Z125 65)⟩,⟨Z1134,Z4524,Z1134,Z1134⟩,⟨Z2032,(R Z6298 u85 85),Z2032,Z2032⟩,⟨(R Z2695 u120 120),(R Z7327 u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z485,Z3642,Z485,Z485⟩,⟨(R Z1358 u94 94),Z4988,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2272 108),Z6534,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2865,(R (R Z7438 u30 30) u94 94),Z2865,Z2865⟩⟩,⟨⟨Z710,Z3835,Z710,Z710⟩,⟨(R u91 Z1591 91),Z5383,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2432,(R Z7103 u85 85),Z2432,Z2432⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7528,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z883,Z4248,Z883,Z883⟩,⟨(R u4 Z1831 4),Z5777,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2578,Z7201,Z2578,Z2578⟩,⟨Z3251,Z7656,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3472,Z7813,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1184,(R Z4576 u120 120),Z1184,Z1184⟩,⟨Z2124,(R (R Z6358 u30 30) u94 94),Z2124,Z2124⟩,⟨(R u101 Z2738 101),(R (R Z7350 u30 30) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3707,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),Z5224,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z6694,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2881,Z7457,Z2881,Z2881⟩⟩,⟨⟨Z755,Z3880,Z755,Z755⟩,⟨Z1642,Z5539,Z1642,Z1642⟩,⟨(R Z2460 u44 44),(R (R Z7123 u30 30) u94 94),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3100,(R Z7572 u85 85),Z3100,Z3100⟩⟩,⟨⟨Z933,Z4308,Z933,Z933⟩,⟨(R u37 Z1876 37),Z5850,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2604,(R Z7224 u85 85),Z2604,Z2604⟩,⟨Z3274,Z7682,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3309,(R (R Z7706 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z1008 4),Z4412,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u37 Z1913 37),Z6111,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2653,Z7253,Z2653,Z2653⟩⟩,⟨⟨(R u8 Z361 8),Z3563,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1221 8),Z4656,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2194 u44 44),Z6456,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7405,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z603,Z3763,Z603,Z603⟩,⟨(R u91 Z1427 91),Z5265,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z7067,Z2367,Z2367⟩,⟨Z2946,Z7488,Z2946,Z2946⟩⟩,⟨⟨Z787,(R Z4107 u120 120),Z787,Z787⟩,⟨Z1712,(R Z5702 u120 120),Z1712,Z1712⟩,⟨Z2481,Z7149,Z2481,Z2481⟩,⟨(R Z3180 u30 30),(R Z7601 u85 85),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3339,(R (R Z7728 u30 30) u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1060,Z4472,Z1060,Z1060⟩,⟨(R u101 Z1995 101),(R (R Z6190 u30 30) u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2673,(R (R Z7296 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z450 65),Z3614,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4712 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z6509 u30 30) u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2845,(R (R Z7423 u30 30) u94 94),Z2845,Z2845⟩⟩,⟨⟨(R Z668 u69 69),Z3816,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1559 27),Z5345,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2404,Z7085,Z2404,Z2404⟩,⟨(R u121 Z2978 121),(R (R Z7513 u30 30) u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4200,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1788,Z5744,Z1788,Z1788⟩,⟨Z2556,Z7188,Z2556,Z2556⟩,⟨Z3211,(R (R Z7642 u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3425,Z7764,(R u65 Z130 65)⟩,⟨Z1148,(R Z4540 u120 120),Z1148,Z1148⟩,⟨(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R Z6308 u30 30) u94 94),(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R (R Z2061 u72 72) u102 102) u120 120)⟩,⟨Z2700,Z7333,Z2700,Z2700⟩⟩,⟨⟨Z499,Z3651,Z499,Z499⟩,⟨(R u27 Z1374 27),(R Z5025 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2276,Z6554,Z2276,Z2276⟩,⟨Z2869,(R (R Z7442 u30 30) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z724,Z3859,Z724,Z724⟩,⟨(R u91 Z1598 91),(R Z5404 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,Z7108,Z2437,Z2437⟩,⟨Z3074,Z7537,Z3074,Z3074⟩⟩,⟨⟨Z898,Z4264,Z898,Z898⟩,⟨(R u108 Z1846 108),(R Z5785 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2584,Z7205,Z2584,Z2584⟩,⟨Z3262,Z7663,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3496,Z7838,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1196 u85 85),Z4592,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2137,Z6366,Z2137,Z2137⟩,⟨Z2755,Z7358,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z550 91),Z3718,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z5234,Z1394,Z1394⟩,⟨Z2329,Z7039,Z2329,Z2329⟩,⟨(R u57 Z2916 57),Z7464,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z760,Z3884,Z760,Z760⟩,⟨Z1652,(R Z5582 u120 120),Z1652,Z1652⟩,⟨Z2465,(R (R Z7127 u30 30) u94 94),Z2465,Z2465⟩,⟨(R u57 Z3118 57),(R Z7577 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z945 27),Z4332,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),Z5855,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2624,Z7232,Z2624,Z2624⟩,⟨Z3278,Z7687,Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3283,(R (R Z7693 u30 30) u94 94),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z4368,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z5862,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2641,(R (R Z7238 u30 30) u94 94),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z310 8),Z3519,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1201,Z4612,Z1201,Z1201⟩,⟨(R u108 Z2154 108),(R (R (R Z6406 u30 30) u85 85) u94 94),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2766,Z7386,Z2766,Z2766⟩⟩,⟨⟨Z560,Z3743,Z560,Z560⟩,⟨(R u27 Z1399 27),(R Z5243 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2340,Z7044,Z2340,Z2340⟩,⟨(R u121 Z2932 121),Z7476,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z770,Z4056,Z770,Z770⟩,⟨Z1657,(R Z5634 u120 120),Z1657,Z1657⟩,⟨Z2470,Z7133,Z2470,Z2470⟩,⟨(R u121 Z3138 121),(R (R (R Z7583 u30 30) u85 85) u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3315 u120 120),(R (R Z7711 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z1026,Z4428,Z1026,Z1026⟩,⟨(R u37 Z1962 37),Z6134,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2658,Z7263,Z2658,Z2658⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3570,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1238,Z4672,Z1238,Z1238⟩,⟨(R u108 Z2203 108),Z6476,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2806,Z7410,Z2806,Z2806⟩⟩,⟨⟨Z618,Z3782,Z618,Z618⟩,⟨Z1447,Z5295,Z1447,Z1447⟩,⟨(R Z2377 u102 102),Z7072,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2951 57),(R Z7496 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z800,Z4124,Z800,Z800⟩,⟨Z1734,Z5732,Z1734,Z1734⟩,⟨(R u121 Z2519 121),Z7163,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3192,(R Z7622 u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z7733,Z88⟩,⟨Z1068,Z4496,Z1068,Z1068⟩,⟨(R u101 Z2000 101),Z6234,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2682,Z7310,Z2682,Z2682⟩⟩,⟨⟨Z471,Z3620,Z471,Z471⟩,⟨(R Z1329 u30 30),Z4724,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2264 108),(R (R Z6516 u30 30) u94 94),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z2856 u120 120),Z7429,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z675,Z3823,Z675,Z675⟩,⟨(R u27 Z1571 27),(R Z5369 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2414,Z7092,Z2414,Z2414⟩,⟨Z2998,(R (R Z7519 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z830,Z4227,Z830,Z830⟩,⟨Z1818,Z5750,Z1818,Z1818⟩,⟨Z2564,Z7193,Z2564,Z2564⟩,⟨Z3234,Z7648,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3441,Z7782,(R u8 (R u4 Z158 4) 8)⟩,⟨Z1163,Z4556,Z1163,Z1163⟩,⟨(R u121 Z2100 121),Z6330,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u37 Z2714 37),Z7341,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z509,Z3668,Z509,Z509⟩,⟨(R u91 Z1381 91),(R Z5052 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z6566,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2874,Z7448,Z2874,Z2874⟩⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,⟨(R Z1628 u30 30),(R Z5412 u120 120),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2445,Z7114,Z2445,Z2445⟩,⟨(R u108 Z3092 108),Z7555,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z916,Z4284,Z916,Z916⟩,⟨(R u108 Z1855 108),Z5826,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2590,Z7213,Z2590,Z2590⟩,⟨Z3267,Z7675,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3294,(R (R Z7697 u30 30) u94 94),(R u1 Z15 1)⟩,⟨Z985,Z4384,Z985,Z985⟩,⟨(R u101 Z1901 101),(R Z5870 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2646,(R (R Z7243 u30 30) u94 94),Z2646,Z2646⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3525,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1210,Z4628,Z1210,Z1210⟩,⟨(R u108 Z2158 108),(R Z6428 u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2775,Z7391,Z2775,Z2775⟩⟩,⟨⟨(R u4 Z576 4),Z3750,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u27 Z1404 27),(R Z5254 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2351,Z7050,Z2351,Z2351⟩,⟨(R u121 Z2936 121),Z7480,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z774,Z4076,Z774,Z774⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5649 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2474 108),Z7137,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u121 Z3149 121),(R (R (R Z7587 u30 30) u85 85) u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3321,(R (R Z7721 u30 30) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1036 u68 68),Z4444,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1972 37),Z6154,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2662,Z7283,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z408 1),Z3578,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4688,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2250 108),(R (R Z6496 u30 30) u94 94),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2819,(R Z7414 u85 85),Z2819,Z2819⟩⟩,⟨⟨Z642,Z3787,Z642,Z642⟩,⟨(R Z1470 u30 30),Z5301,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,Z7077,Z2382,Z2382⟩,⟨(R u57 Z2955 57),Z7503,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z809,Z4164,Z809,Z809⟩,⟨(R Z1759 u102 102),Z5737,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2532 121),Z7169,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3201,(R (R Z7634 u30 30) u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3390,Z7740,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1102,Z4512,Z1102,Z1102⟩,⟨(R u8 Z2029 8),(R (R Z6252 u30 30) u94 94),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2689,(R (R (R Z7321 u30 30) u85 85) u94 94),Z2689,Z2689⟩⟩,⟨⟨Z480,Z3637,Z480,Z480⟩,⟨(R Z1354 u94 94),Z4931,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2268 108),(R (R Z6530 u30 30) u94 94),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2862,(R (R Z7434 u30 30) u94 94),Z2862,Z2862⟩⟩,⟨⟨(R u70 Z702 70),Z3829,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1585 91),Z5377,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,(R Z7097 u85 85),Z2429,Z2429⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7523,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4240 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u4 Z1825 4),Z5773,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2570,Z7198,Z2570,Z2570⟩,⟨Z3245,Z7652,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3447,Z7806,(R u4 Z165 4)⟩,⟨Z1181,Z4568,Z1181,Z1181⟩,⟨Z2112,Z6342,Z2112,Z2112⟩,⟨(R u101 Z2729 101),(R (R Z7347 u30 30) u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3691,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z5197,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z6624,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2878,Z7452,Z2878,Z2878⟩⟩,⟨⟨Z752,Z3875,Z752,Z752⟩,⟨(R Z1632 u30 30),Z5536,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2455,(R (R Z7119 u30 30) u94 94),Z2455,Z2455⟩,⟨Z3096,(R (R (R Z7567 u30 30) u85 85) u94 94),Z3096,Z3096⟩⟩,⟨⟨Z927,(R Z4299 u120 120),Z927,Z927⟩,⟨(R Z1867 u68 68),(R Z5847 u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2594,(R Z7221 u85 85),Z2594,Z2594⟩,⟨Z3271,Z7679,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3302,(R (R Z7702 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z1002,Z4400,Z1002,Z1002⟩,⟨(R u37 Z1908 37),Z6106,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2650,(R (R Z7247 u30 30) u94 94),Z2650,Z2650⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3543,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u8 Z1218 8),Z4644,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2188,(R (R Z6451 u30 30) u94 94),Z2188,Z2188⟩,⟨Z2779,Z7401,Z2779,Z2779⟩⟩,⟨⟨Z592,Z3757,Z592,Z592⟩,⟨(R u91 Z1424 91),Z5262,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2355,(R (R Z7057 u30 30) u94 94),Z2355,Z2355⟩,⟨(R u121 Z2942 121),Z7484,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4092,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5690,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2478 108),Z7144,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3166,(R Z7596 u85 85),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R (R Z7725 u30 30) u94 94),(R u1 Z44 1)⟩,⟨(R Z1040 u68 68),Z4460,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1986 101),Z6174,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2666,Z7290,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z437 65),Z3593,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4700,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),(R (R Z6502 u30 30) u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2830,(R Z7420 u85 85),Z2830,Z2830⟩⟩,⟨⟨Z648,Z3811,Z648,Z648⟩,⟨Z1553,Z5313,Z1553,Z1553⟩,⟨Z2392,Z7081,Z2392,Z2392⟩,⟨(R u121 Z2975 121),Z7509,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z819,Z4184,Z819,Z819⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨Z2547,Z7176,Z2547,Z2547⟩,⟨(R Z3208 u94 94),(R (R Z7639 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,Z7754,(R u65 Z126 65)⟩,⟨(R u70 Z1137 70),Z4528,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z6305 u30 30) u94 94),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R Z2696 u120 120),(R Z7329 u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z492,Z3644,Z492,Z492⟩,⟨(R u27 Z1363 27),(R Z5008 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2273 108),Z6536,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2866,(R (R Z7439 u30 30) u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u70 Z712 70),Z3837,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1592 91),Z5384,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2433,(R Z7104 u85 85),Z2433,Z2433⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7529,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z885,Z4252,Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z5779 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2579,(R Z7202 u85 85),Z2579,Z2579⟩,⟨Z3258,Z7657,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3488,Z7815,(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1193,Z4580,Z1193,Z1193⟩,⟨Z2126,(R (R Z6360 u30 30) u94 94),Z2126,Z2126⟩,⟨(R u101 Z2740 101),(R (R Z7351 u30 30) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z534,Z3713,Z534,Z534⟩,⟨(R u91 Z1390 91),Z5230,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z6698,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2884,Z7460,Z2884,Z2884⟩⟩,⟨⟨Z757,Z3881,Z757,Z757⟩,⟨Z1649,Z5550,Z1649,Z1649⟩,⟨(R u108 Z2462 108),(R (R Z7124 u30 30) u94 94),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3105,(R Z7573 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z934,Z4312,Z934,Z934⟩,⟨(R u37 Z1878 37),Z5851,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2616,(R Z7225 u85 85),Z2616,Z2616⟩,⟨Z3275,Z7683,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3311 u120 120),(R (R Z7707 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z1011,Z4415,Z1011,Z1011⟩,⟨Z1958,Z6112,Z1958,Z1958⟩,⟨Z2654,Z7254,Z2654,Z2654⟩⟩,⟨⟨(R u8 Z362 8),Z3564,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1223,(R Z4659 u120 120),Z1223,Z1223⟩,⟨(R Z2195 u44 44),Z6458,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7406,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z604 108),Z3764,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1428 91),Z5266,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,Z7068,Z2368,Z2368⟩,⟨(R u57 Z2947 57),(R Z7489 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z791 8),(R Z4108 u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1723,(R Z5704 u120 120),Z1723,Z1723⟩,⟨Z2485,Z7150,Z2485,Z2485⟩,⟨(R Z3182 u30 30),(R Z7618 u85 85),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3341,(R (R Z7729 u30 30) u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1063,Z4476,Z1063,Z1063⟩,⟨(R u101 Z1996 101),(R (R Z6192 u30 30) u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2675,Z7303,Z2675,Z2675⟩⟩,⟨⟨Z455,Z3615,Z455,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4715 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2260 108),(R (R Z6510 u30 30) u94 94),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2850,Z7424,Z2850,Z2850⟩⟩,⟨⟨(R Z669 u69 69),Z3817,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1560 27),Z5346,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2406,Z7086,Z2406,Z2406⟩,⟨(R u121 Z2979 121),(R (R Z7514 u30 30) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z826,Z4204,Z826,Z826⟩,⟨Z1812,Z5745,Z1812,Z1812⟩,⟨Z2557,(R Z7189 u85 85),Z2557,Z2557⟩,⟨Z3214,Z7643,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3433,Z7765,(R Z139 u68 68)⟩,⟨Z1151,Z4544,Z1151,Z1151⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6310,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u37 Z2703 37),Z7335,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,⟨(R u27 Z1377 27),Z5028,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),Z6556,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2870,(R (R Z7443 u30 30) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z726,Z3860,Z726,Z726⟩,⟨Z1606,Z5405,Z1606,Z1606⟩,⟨Z2438,Z7109,Z2438,Z2438⟩,⟨(R Z3075 u44 44),Z7540,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z901,Z4268,Z901,Z901⟩,⟨Z1847,Z5796,Z1847,Z1847⟩,⟨Z2585,Z7206,Z2585,Z2585⟩,⟨Z3263,Z7664,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3508,Z7839,(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R Z1197 u85 85),Z4593,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2138 u44 44),Z6394,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2758,Z7360,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z554 91),Z3719,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5235,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2330,(R Z7040 u85 85),Z2330,Z2330⟩,⟨(R u57 Z2925 57),Z7465,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z761,Z3885,Z761,Z761⟩,⟨(R Z1653 u94 94),Z5595,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u108 Z2466 108),Z7128,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R u57 Z3123 57),(R (R (R Z7578 u30 30) u85 85) u94 94),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u27 Z951 27),Z4348,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1883 37),(R Z5857 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2626,Z7233,Z2626,Z2626⟩,⟨Z3279,(R (R Z7688 u30 30) u94 94),Z3279,Z3279⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34493 ok34493)
