import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s31122 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 900827140743299136) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9297996778346138517550) (lf 13490512069) (lf 13490512069)) (node (lf 136904835670185) (lf 1153043559928037470) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354310794) (lf 3375481) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318457409704) (lf 1135030264486920288) (lf 97318457409704) (lf 97318457409704)) (node (lf 16040714383) (lf 15570722958) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 1153018271965904922) (lf 2056419) (lf 2056419))) (node (node (lf 102815008776339) (lf 1035935127148740636) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 9371720694350722990108) (lf 12416622745) (lf 12416622745)) (node (lf 1117010369560772760) (lf 15570722992) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889492573) (lf 129754184122410) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 237593) (lf 107213927350316) (lf 237593) (lf 237593)) (node (lf 9298023808194401697948) (lf 8265006123018195828766) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 114359545217050) (lf 15101321437) (lf 15101321437)) (node (lf 70926084087873) (lf 8707854098070271393852) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 10994736874783114616866) (lf 1135014321366990912) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1908937) (lf 9371900858127027437632) (lf 1908937) (lf 1908937)) (node (lf 59930565189677) (lf 8117306064141126238228) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 1135033563021803622) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 135803645886484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 1062977065743908890) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241361947) (lf 954849991749959710) (lf 6241361947) (lf 6241361947)) (node (lf 138001394393243) (lf 837755300114546716) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 135803646279748) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 1062970465587003434) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15235063971) (lf 95666840666158) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 8265096200508301541416) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 13959807018) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162371) (lf 1044956072983101508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (node (lf 130304812916909) (lf 1008922874092453972) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 9372062998708729348180) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 936852086518677524) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230220957683957892) (lf 1008913529116033048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 8265006119719660945432) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 114361223118884) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 1153018272636993572) (lf 2089207) (lf 2089207))) (node (node (lf 120956816408724) (lf 878297596123529256) (lf 120956816408724) (lf 120956816408724)) (node (lf 68723570860061) (lf 9371900838335818137628) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 122059750793310) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 127556503601220) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229469349) (lf 1008913530995081268) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305118384) (lf 9371783753541599313964) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307766132901) (lf 140749300678784) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375385) (lf 1062971571809648734) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11342651525) (lf 3506533) (lf 11342651525) (lf 11342651525)) (node (lf 105015240155279) (lf 117657073221718) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480325) (lf 9529876522) (lf 15906480325) (lf 15906480325)) (node (lf 1657395039200723052) (lf 1153035863749296148) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3825410069) (lf 783712106397941788) (lf 3825410069) (lf 3825410069)) (node (lf 2023591) (lf 756690506821730332) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 16577789994) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 1071971071530221604) (lf 8523849851) (lf 8523849851))) (node (node (lf 855771350710796430) (lf 1135014319756378152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021045) (lf 1116978477548830748) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 135805659840622) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841345) (lf 130857454403694) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503532199) (lf 954870335869190202) (lf 15503532199) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 9371900847131911159852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 114362498007110) (lf 131407277777095) (lf 131407277777095)) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 963877535526600768) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 8486340042399976734772) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 1071986463216615532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1035953271707844708) (lf 1466419) (lf 1466419)) (node (lf 123159329751244) (lf 130851414065203) (lf 123159329751244) (lf 123159329751244)) (node (lf 1859763) (lf 1044938477978222618) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 1116999920441557020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 7895990175650529263644) (lf 16711688377) (lf 16711688377)) (node (lf 6376104027) (lf 140749502283904) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 1071960072789655594) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 794653) (lf 1135014320024813612) (lf 794653) (lf 794653)) (node (lf 1564735) (lf 9298194927933650157598) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 90169483280420) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 936857587298123844) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 1135012667536048192) (lf 876611) (lf 876611)) (node (lf 68727060930605) (lf 114359141744660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 136352529055856) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 135801498451994) (lf 14295916693) (lf 14295916693)) (node (lf 16712114357) (lf 882795691481841700) (lf 16712114357) (lf 16712114357))) (node (node (lf 499741) (lf 1026907585788018718) (lf 499741) (lf 499741)) (node (lf 1126003273486450842) (lf 9371810766343270563868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 135805256892484) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 140753058660394) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29140078370853) (lf 1135014320159031342) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 129751902421034) (lf 59930162274341) (lf 59930162274341)) (node (lf 3449251) (lf 1062977068562481220) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (node (lf 129754184655012) (lf 1035944475614822484) (lf 129754184655012) (lf 129754184655012)) (node (lf 1925259) (lf 9372081023002843512934) (lf 1925259) (lf 1925259)) (node (lf 62129856897071) (lf 7305793440084505690132) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893331) (lf 83572212760600) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 7895918118056491204636) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 1062947929356861476) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623476) (lf 8707709969688055742500) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1302559) (lf 878307491728326696) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 9371909845535072895004) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265136760400524181660) (lf 15570960503) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304358985951) (lf 114362498285638) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8412526040113757855906) (lf 1035935128759353396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231119024) (lf 9298023798844391161900) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497435301) (lf 999902480899489852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195163) (lf 130857454665838) (lf 3195163) (lf 3195163)))) (node (node (node (lf 109961364422788) (lf 3244397) (lf 109961364422788) (lf 109961364422788)) (node (lf 855780697969049742) (lf 1135024763170685014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989319) (lf 103363622961203) (lf 6375989319) (lf 6375989319)) (node (lf 958515) (lf 8781713109969049321492) (lf 958515) (lf 958515))) (node (node (lf 1253527) (lf 837755301926486044) (lf 1253527) (lf 1253527)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 103366106939452) (lf 15101239497) (lf 15101239497)) (node (lf 17114833147) (lf 1044957170347261988) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581552427150) (lf 878300894926897196) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557138605) (lf 9372062967922403770396) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 846758103336058900) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023743073) (lf 936856487249608764) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503581351) (lf 1026922978950807610) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 8412724198492798189612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 15570960526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260715)))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1026927930309902400) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035269) (lf 954865383100809274) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7231817312605183361044) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 1117018065000661092) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 1112473780288176148) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 1044942876024799258) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378261) (lf 1144021518205829148) (lf 1946378261) (lf 1946378261)) (node (lf 9150449853405299277976) (lf 783712104586002460) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087635) (lf 990895278289027123) (lf 6376087635) (lf 6376087635)) (node (lf 114852565098911132447113276) (lf 1071964470836232234) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6510092313) (lf 878307492130979886) (lf 6510092313) (lf 6510092313)) (node (lf 4228341807) (lf 7379472340983537303592) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474257) (lf 114360216305700) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224555201) (lf 8707755023276515573828) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 172037) (lf 3162443) (lf 172037) (lf 172037)) (node (lf 4094009387) (lf 109964249923656) (lf 4094009387) (lf 4094009387)) (node (lf 1679555) (lf 9372081002112122585152) (lf 1679555) (lf 1679555)) (node (lf 110016824881924623630434348) (lf 846773496901500948) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 99516339658901) (lf 878300893584719896) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 1135043454868357240) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 135803645935642) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 1153011673150603300) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361941) (lf 107212987826206) (lf 6241361941) (lf 6241361941)) (node (lf 35738222026797) (lf 9150485866255372320796) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718556701) (lf 1112519962998456388) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 882808892869345340) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88253503491431971867082756) (lf 864790093830291508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575997) (lf 8264952087519248678956) (lf 8657575997) (lf 8657575997)) (node (lf 13134604257418382180388) (lf 107763951845444) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178765) (lf 127557309087814) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3342685) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1117009268907638868) (lf 1433647) (lf 1433647)) (node (lf 630853) (lf 9372081032898448162936) (lf 630853) (lf 630853)) (node (lf 110620845065368920025317422) (lf 8707745989688981749780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 1134990678310223896) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 9371657643955939688476) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 16577331242) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283625) (lf 1044942876695887908) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6375596055) (lf 1026913083346157608) (lf 6375596055) (lf 6375596055)) (node (lf 95507501207548606221221916) (lf 9371954881531346681884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976408625308) (lf 130855843250227) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099734106302) (lf 15570960560) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113757855876) (lf 1116999922052169780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 8412616112101741101100) (lf 581699) (lf 581699)) (node (lf 8707908163813707907236) (lf 891820487888912452) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326235) (lf 8781713149551467921500) (lf 3326235) (lf 3326235)))) (node (node (node (lf 109962438312068) (lf 3309935) (lf 109962438312068) (lf 109962438312068)) (node (lf 8781505959783715618958) (lf 1026943873429831776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966989007) (lf 13960110222) (lf 14966989007) (lf 14966989007)) (node (lf 2056437) (lf 846761396367867930) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 900805696709787676) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 7379472334386467536924) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 13960085555) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 1153049058962571300) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362330141) (lf 900827139401121836) (lf 4362330141) (lf 4362330141)) (node (lf 139101174472877) (lf 7822194193255813709854) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 990873291412176916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590881) (lf 9445615774628938547260) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1333096278779019300) (lf 107214866874426) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98531217821735768226848834) (lf 9150620983040286703660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835916005) (lf 999920073085534300) (lf 136904835916005) (lf 136904835916005)) (lf 3408175)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 107215269527616) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1135009369001164858) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 8707556838504631844884) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 1144039662764933220) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 882803943187972116) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1062963871604375578) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378261) (lf 878300893987373086) (lf 1946378261) (lf 1946378261)) (node (lf 67623924883483) (lf 7084360458003596869660) (lf 67623924883483) (lf 67623924883483)) (node (lf 8255135771) (lf 127555966754876) (lf 8255135771) (lf 8255135771)) (node (lf 139105067180253) (lf 129756331606058) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2885984291) (lf 1026916381881040942) (lf 2885984291) (lf 2885984291)) (node (lf 12953575611) (lf 9371720700947792756776) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1062939681543258148) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171569856) (lf 127557309071428) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 7315234853) (lf 1144024265844047944) (lf 7315234853) (lf 7315234853)) (node (lf 1695939) (lf 1117009263874408532) (lf 1695939) (lf 1695939)) (node (lf 1135037413930598604) (lf 999895884232376340) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136348821) (lf 900803497686532120) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 1144052853146370172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 98418103189540) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040503) (lf 990888686051360804) (lf 1040503) (lf 1040503))) (node (node (lf 121506572230805) (lf 1135014319085289502) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 8412670146501176623132) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726917660) (lf 120960238452787) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445872513899808129212) (lf 1062952877964492860) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499043) (lf 954870335466537012) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 7896044227642150830124) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681061) (lf 122057603006558) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326221) (lf 1062970472298020956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 1144030866671910996) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027432133) (lf 135799619305492) (lf 14027432133) (lf 14027432133)) (node (lf 1076488969238724782) (lf 999913476418420756) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429642887) (lf 711654512359882780) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 7379454319987958022172) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 13959061546) (lf 16711868629) (lf 16711868629)) (node (lf 17249018089) (lf 990906278237405220) (lf 17249018089) (lf 17249018089))) (node (node (lf 105014032031887) (lf 107213658914856) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 9371972895929856196636) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690001951) (lf 1112518865097424988) (lf 53332690001951) (lf 53332690001951)) (node (lf 2105473) (lf 127558114213980) (lf 2105473) (lf 2105473))) (node (node (lf 6912598055) (lf 1144021519816441908) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 8265096202707324796972) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 127556503322692) (lf 1892455) (lf 1892455)) (lf 3309861))) (node (node (node (lf 1207006484530167812) (lf 3391859) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 106114751783081) (lf 123158389456992) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 135804451143772) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 114361021710362) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501156891) (lf 1008892087766876188) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639529) (lf 8486276978811053899804) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 120958090969139) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 107763951239210) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509813785) (lf 1026915282369413164) (lf 6509813785) (lf 6509813785)) (node (lf 139100905971869) (lf 9150359766565317345310) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 1071938084704993300) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 127557309005884) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 162731479343142) (lf 1135014320964337722) (lf 162731479343142) (lf 162731479343142)) (node (lf 7896134315035445444742) (lf 1144008871808729132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 1153042460416409692) (lf 128108608430249) (lf 128108608430249)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 954868683447631936) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399367) (lf 9150539919346505515054) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129425608) (lf 129757942497388) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7600842271574514024582) (lf 3408249) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105564995961004) (lf 1144037459983581280) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 16577790094) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056403) (lf 7231970438291049119770) (lf 2056403) (lf 2056403))) (node (node (lf 120409073901723) (lf 85771236016156) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 6862972507520915324956) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253129368) (lf 129754386006124) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492541) (lf 130853695766570) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4362313753) (lf 1116987274916986924) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401632412) (lf 954849989938020382) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025212113) (lf 990876589947060250) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304359002361) (lf 8781641074365243818044) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318609451) (lf 1144019867797536832) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 745549) (lf 9298167925027583557696) (lf 745549) (lf 745549)) (node (lf 68726792478765) (lf 1044925283435839508) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371656237074) (lf 3408255) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337364) (lf 1144040758518464614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 127555362521108) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980582645) (lf 1153049058291482650) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569883) (lf 954870333990141982) (lf 51131384569883) (lf 51131384569883)) (node (lf 855787295844221082) (lf 9150422815860589019164) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 990899682174271556) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719037) (lf 1062971565098647594) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15235080355) (lf 107214061568046) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 9298113868637915480104) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 120955809267754) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8707854102468317904964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 1008922877850550356) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925315) (lf 9372081013107238862932) (lf 1925315) (lf 1925315)) (node (lf 1135037413527748780) (lf 8117414150532183326740) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237015) (lf 1026904287253135384) (lf 1237015) (lf 1237015)) (node (lf 417831) (lf 8412580072309605793816) (lf 417831) (lf 417831)) (node (lf 52232641372183) (lf 135803646017572) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 7231970443788607258660) (lf 2023655) (lf 2023655))) (node (node (lf 120958896808090) (lf 878300894658461736) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221977645) (lf 8265105201110486532124) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 135804585902174) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634747966) (lf 1062957276011003972) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229502117) (lf 1026919680415924276) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 8412580083304722071596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474179749) (lf 882808890587643964) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408153) (lf 1071978771064406110) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490266245) (lf 3359079) (lf 13490266245) (lf 13490266245)) (node (lf 131404458762415) (lf 117660831318102) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 12013649962) (lf 15906611405) (lf 15906611405)) (node (lf 202318730371182) (lf 1044956069761875988) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 1261038683667218452) (lf 878297595318222876) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2023575) (lf 9150341751067296202780) (lf 2023575) (lf 2023575)) (node (lf 16711868617) (lf 129754385449002) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 1153035864823037988) (lf 8389615675) (lf 8389615675))) (node (node (lf 999886538786652302) (lf 1144021519011135528) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399599773) (lf 1134992876326748188) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862871) (lf 738671712278970388) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808625) (lf 140753059053696) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745419427) (lf 963877535123947578) (lf 11745419427) (lf 11745419427)) (node (lf 97926681115943859833552900) (lf 8265105209906579554348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407277777063) (lf 127556637540422) (lf 131407277777063) (lf 131407277777063)) (lf 3522857)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 1008911878976176192) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646791) (lf 837768494254080052) (lf 1646791) (lf 1646791)) (node (lf 1117020816129196200) (lf 1153051256509431916) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 434227) (lf 125353654616164) (lf 434227) (lf 434227)) (node (lf 123159329751240) (lf 130853897355374) (lf 123159329751240) (lf 123159329751240)) (node (lf 9224480056518695862450) (lf 936856484967907354) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 1134992877333479452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 8264925057125391384604) (lf 12416524441) (lf 12416524441)) (node (lf 6241869907) (lf 140754065686656) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658419804) (lf 114362363183146) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6510092317) (lf 1144008872681259052) (lf 6510092317) (lf 6510092317)) (node (lf 4362592315) (lf 1134993975838375966) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490641) (lf 96768030261284) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358772929) (lf 8117459212916736180292) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 33538124898341) (lf 1008916277022687304) (lf 33538124898341) (lf 33538124898341)) (node (lf 876635) (lf 1144019866925006912) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 990873288056324116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 138551552344176) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 882803943590625306) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549861) (lf 114360215486500) (lf 16980549861) (lf 16980549861))) (node (node (lf 761885) (lf 1026927928028200990) (lf 761885) (lf 761885)) (node (lf 1126004372998078618) (lf 7822320292945868685340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 1062957276212330564) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 1071986461069115434) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528357437477) (lf 1144009972192886830) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 9150368781461153497132) (lf 17114325151) (lf 17114325151)) (node (lf 64328208785445) (lf 130851414065194) (lf 64328208785445) (lf 64328208785445)) (node (lf 3514795) (lf 1071984267817238596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3244381) (lf 1171591) (lf 1171591)) (node (lf 129754989985965) (lf 116557561593940) (lf 129754989985965) (lf 129754989985965)) (node (lf 8634058124478226382986) (lf 1135043453861691504) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826572574767) (lf 936856484565254164) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671562903) (lf 107212585173016) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 8264852999531353325596) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 1112518861339328548) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 8781496945983028166692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2080595991) (lf 954870334661230632) (lf 2080595991) (lf 2080595991)) (node (lf 33538661785629) (lf 8412724189696705167388) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344028) (lf 16577790160) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304358887647) (lf 1153030368070205510) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412490009117514285188) (lf 98965375549492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620096901296) (lf 9371810775139363586092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134705543946405) (lf 127555966451772) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244315) (lf 140753059315840) (lf 3244315) (lf 3244315)))) (node (node (node (lf 109962438164612) (lf 3309933) (lf 109962438164612) (lf 109962438164612)) (node (lf 1071961176731410598) (lf 1135024766928781398) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 107764153172036) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 936838892781600794) (lf 1007667) (lf 1007667))) (node (node (lf 12416393365) (lf 878304192388087836) (lf 12416393365) (lf 12416393365)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 135802303938620) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 8707863092075386617892) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 878304193461829676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138589) (lf 9372080982320913285148) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 882786900355088404) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023743041) (lf 8117450201319434911804) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15503515783) (lf 1026927929907249210) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 9298167914032467279916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 129756331884652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 1035933476740448320) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 9150539925943575281722) (lf 14027399365) (lf 14027399365)) (node (lf 7315742763) (lf 936833394820726804) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 1135032459752079460) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 81367283351572) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 8781541976481743814682) (lf 8121131093) (lf 8121131093))) (node (node (lf 237595) (lf 774706006654812190) (lf 237595) (lf 237595)) (node (lf 1531963) (lf 9150368772665060474908) (lf 1531963) (lf 1531963)) (node (lf 8255168603) (lf 990895284127760444) (lf 8255168603) (lf 8255168603)) (node (lf 141304224768237) (lf 120960238452778) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 794689) (lf 954870335063883822) (lf 794689) (lf 794689)) (node (lf 4228341791) (lf 7822194198753371848744) (lf 4228341791) (lf 4228341791)) (node (lf 17248821457) (lf 990882087505199140) (lf 17248821457) (lf 17248821457)) (node (lf 141303956119745) (lf 8781541999571487998020) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 303109) (lf 3195211) (lf 303109) (lf 303109)) (node (lf 59927477723179) (lf 1117002668079775816) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794253) (lf 8412724220483030745172) (lf 1794253) (lf 1794253)) (node (lf 110016824868412175078228012) (lf 882802293920530452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525703317) (lf 878304192119652376) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 1135043458626453624) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 90163376373796) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 846773497975242788) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569877) (lf 1116979578335592478) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 9298059818845317169180) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983244) (lf 114362497417267) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445872513900345131228) (lf 114361827196988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274378863047984037892) (lf 878307492533633076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705601592) (lf 9371756731943835041836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307766132963) (lf 108863463473222) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244301) (lf 1062963874557165638) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3162463) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 1135023663659057236) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315628109) (lf 16576307242) (lf 7315628109) (lf 7315628109)) (node (lf 140203773452463) (lf 8781532965983954173972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 6346436651858344083484) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 103358119960618) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 8707745998485074772004) (lf 17249018101) (lf 17249018101))) (node (node (lf 52228882915351) (lf 1026927928699289640) (lf 52228882915351) (lf 52228882915351)) (node (lf 95509714830349899919622172) (lf 1026906484464451612) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1826911) (lf 130855843815534) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 129756332163180) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 1135006071473012788) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9150485875051465343020) (lf 1614019) (lf 1614019)) (node (lf 9003056068993060733092) (lf 114362363789380) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 1062977070307311710) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171595) (lf 3441009) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 1035951068926492768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 13959807095) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 114359544397850) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 954848892238331932) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 7822194192156302082076) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 13960110256) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 9445795905419894161444) (lf 17114816731) (lf 17114816731))) (node (node (lf 6509813789) (lf 954870334929666092) (lf 6509813789) (lf 6509813789)) (node (lf 139101174472861) (lf 7895981169550786134046) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 999880490666934292) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590849) (lf 936857586761252924) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1333096278779019300) (lf 1116994971498381370) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98531217785703672605851654) (lf 9298194935630231552044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 127558113935452) (lf 128108608659657) (lf 128108608659657)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1116998270033264704) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 9298276008120105762874) (lf 15638077641) (lf 15638077641)) (node (lf 15906726115) (lf 8781343814799604269076) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 126456924340326) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1112496870032703508) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 1071971070859132954) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 837756401438113822) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 7822257242551085383708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967087323) (lf 135805256826940) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 130855843250218) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2886000675) (lf 1026927929101942830) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 9297942731852075089960) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 11812323370) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124213952) (lf 1062963874422947908) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 7315365933) (lf 1144024269602144328) (lf 7315365933) (lf 7315365933)) (node (lf 1794255) (lf 1135023662652325972) (lf 1794255) (lf 1794255)) (node (lf 1135037413930598572) (lf 1153018271563251732) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6641530511650192507012) (lf 954870333587488792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 1144052856904466556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 882803944261713956) (lf 121510330671253) (lf 121510330671253)) (node (lf 974951) (lf 127555161325604) (lf 974951) (lf 974951))) (node (node (lf 121508719730843) (lf 1144001176099864606) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 954848890426392604) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121517887267174711324) (lf 120960239165532) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9335178535360133824700) (lf 891820490170613828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436579) (lf 963869285632622644) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171377) (lf 837764096207568940) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 15570698382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227925) (lf 1071977671552778332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (node (lf 1360147564766552102) (lf 1008923973604081750) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14832771277) (lf 98416626614298) (lf 14832771277) (lf 14832771277)) (node (lf 1144045712696787118) (lf 127557308678164) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7895918115861830975622) (lf 878288799225069596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 13960110122) (lf 14430150809) (lf 14430150809)) (node (lf 16712016057) (lf 999913477492162596) (lf 16712016057) (lf 16712016057))) (node (node (lf 122606218076303) (lf 1116985075893731368) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 1035913683719208988) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701855) (lf 135805257105502) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 1062970470150537308) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11342766243) (lf 864793392365174842) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 8486457131592242069548) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 1062957273729302596) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375401))) (node (node (node (lf 783713206178758790) (lf 3424627) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766697) (lf 1117015862219309152) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893165199) (lf 122057804333150) (lf 13893165199) (lf 13893165199)) (node (lf 2023651) (lf 990888685380272154) (lf 2023651) (lf 2023651))) (node (node (lf 10404369013426366930962) (lf 1008913529384468508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639513) (lf 774704905331245084) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 120958292983900) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 13960085546) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 532511) (lf 1026927928967725100) (lf 532511) (lf 532511)) (node (lf 139100905906333) (lf 9371720695450234617886) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338141) (lf 1153002877997809684) (lf 6510338141) (lf 6510338141)) (node (lf 70926621089889) (lf 1062963873886076988) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 162731479343140) (lf 1144016569262653498) (lf 162731479343140) (lf 162731479343140)) (node (lf 8486430125394151096454) (lf 9298276000423524368428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 127558248153182) (lf 136904835899593) (lf 136904835899593)) (lf 3473717))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 954870336271843392) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035271) (lf 9298276001523035996206) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425576) (lf 130857454125166) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 105564995961000) (lf 1144037463741677664) (lf 105564995961000) (lf 105564995961000)) (node (lf 1008921229322191048) (lf 129754385727596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 936852086921330714) (lf 2056371) (lf 2056371))) (node (node (lf 6862900449933387776138) (lf 107212853608476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 7379481341585722294300) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867118911640) (lf 135805525164140) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889361469) (lf 114361826246698) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6509797401) (lf 1116999921515298860) (lf 6509797401) (lf 6509797401)) (node (lf 9298010295745849426076) (lf 9298113863140357341214) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490653) (lf 127553684750362) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002337) (lf 1062977068025610300) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 10994736881380184383522) (lf 1144021520621748288) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 876621) (lf 9371954901322555981888) (lf 876621) (lf 876621)) (node (lf 68727060930661) (lf 8707601874500905631764) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371454885892) (lf 3441023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 1144040762276560998) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804051) (lf 135805256499220) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 96768029442084) (lf 16712114405) (lf 16712114405))) (node (node (lf 237589) (lf 1008893187278503966) (lf 237589) (lf 237589)) (node (lf 1126004373065261234) (lf 9297996768450533867548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 1112510067393658948) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653533) (lf 129757942218794) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1017911383462019235) (lf 1116999921649516590) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325179) (lf 9371900844932887904296) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520101) (lf 122055320911914) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326211) (lf 8781641078763290329156) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 103365905588388) (lf 1026937272601968724) (lf 103365905588388) (lf 103365905588388)) (node (lf 1925339) (lf 9298185957018279116896) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 8191201126827155750932) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 1035911486507892760) (lf 5838675991) (lf 5838675991)) (node (lf 319511) (lf 9371810764144247308312) (lf 319511) (lf 319511)) (node (lf 12618104422856248672278) (lf 127555362652196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 936852087592419364) (lf 2023639) (lf 2023639))) (node (node (lf 990895282651873428) (lf 878304193193394216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738221977629) (lf 963856089681149980) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 15570960435) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634616894) (lf 1071964475265761348) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229436549) (lf 1026927929504596020) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 864785693971841068) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134706081079493) (lf 114361826918460) (lf 134706081079493) (lf 134706081079493)) (node (lf 3490073) (lf 1153043564357222494) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13490266265) (lf 3424615) (lf 13490266265) (lf 13490266265)) (node (lf 131403519221903) (lf 1117010364661170262) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472298815684) (lf 11812323379) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 202318730371180) (lf 8707854076080038838292) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 10268893333) (lf 810733704162213916) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361316282518) (lf 9297915703657241051164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 135805524607018) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 1044956070835617828) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 878297596391964716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021037) (lf 1144000075715706908) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 81373390258196) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 1071986465498316908) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503515811) (lf 1008908580441292858) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 9150548925446248644652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 120960238862428) (lf 128108608413863) (lf 128108608413863)) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416524453) (lf 1008913531800387648) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 9371783757939645825076) (lf 15638012103) (lf 15638012103)) (node (lf 1117020815994978472) (lf 693635709294297108) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 125357412712548) (lf 483379) (lf 483379)) (node (lf 123159329734856) (lf 135805659103342) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 8117450182627737239578) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 1135014318951071772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 8412499009715336232988) (lf 16711622825) (lf 16711622825)) (node (lf 8255152219) (lf 114361827221564) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658419772) (lf 127556502716458) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 532505) (lf 1144021519279570988) (lf 532505) (lf 532505)) (node (lf 4362592287) (lf 9372080983420424912926) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 846766899429081124) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751841) (lf 8191246189211708604484) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 1008916280780783688) (lf 3020251173) (lf 3020251173)) (node (lf 12175328519692063703106) (lf 9298276011418640646208) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 110016824881924623630630988) (lf 127553281277972) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117108525670547) (lf 878294296514854936) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 139647305891952) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 1112496870435356698) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 127554355019812) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241624093) (lf 1035935127282958366) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 8265042150715703230492) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 1112518863486812228) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 1153051255569743914) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894308389) (lf 1144021519413788718) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588751483038) (lf 7084360466799689891884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418382426180) (lf 140747018862634) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3547567) (lf 8781713136357328388164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3277149) (lf 1237127) (lf 1237127)) (node (lf 129754989961380) (lf 116561319690324) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241755205) (lf 1144050653250650224) (lf 6241755205) (lf 6241755205)) (node (lf 69826438291503) (lf 8117450179329202356244) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893319) (lf 1116976279800709144) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 711654510547943452) (lf 1515687) (lf 1515687)) (node (lf 14967038151) (lf 11811577898) (lf 14967038151) (lf 14967038151)) (node (lf 1693419988264583224) (lf 936856485638996004) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 4228112411) (lf 1008898684836642856) (lf 4228112411) (lf 4228112411)) (node (lf 68723570810909) (lf 1008892085954936860) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811278492) (lf 129756332187756) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358756543) (lf 120960239140956) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412526037914533249156) (lf 107214464221236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 1062952875682791484) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 1071986467645800556) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812294652477572) (lf 3342701) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 1071953480082833550) (lf 1144031962425442390) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449862223) (lf 135802840531012) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 1044925283838492698) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253525) (lf 864776899690758172) (lf 1253525) (lf 1253525)) (node (lf 3825639449) (lf 6862963500321660567580) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 107764153450564) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 1062977066414997540) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080612377) (lf 864785695783780396) (lf 2080612377) (lf 2080612377)) (node (lf 139101174472885) (lf 6346436652957855711262) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 891794099609845780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023611969) (lf 1044942878306500668) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8486285992611741450374) (lf 1035935129162006586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 130855843512430) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 128105521225897) (lf 1035935129564659776) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012101) (lf 9298113878533520130106) (lf 15638012101) (lf 15638012101)) (node (lf 8255299691) (lf 8117261028144852451348) (lf 8255299691) (lf 8255299691))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 1135032463510175844) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 98418103058452) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 990906277566316570) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878299) (lf 878296495940796446) (lf 4093878299) (lf 4093878299)) (node (lf 33539064422427) (lf 9297942725255005323292) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087579) (lf 1112510066856788028) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768221) (lf 122059750096938) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10625756967207314882584) (lf 963877534318641198) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8523341883) (lf 9150359772062875484200) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564942032) (lf 999889286759956516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564759124410592) (lf 990906280384888900) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 565253) (lf 3260747) (lf 565253) (lf 565253)) (node (lf 7315234859) (lf 1135017066589290568) (lf 7315234859) (lf 7315234859)) (node (lf 1925325) (lf 9298185950421209350228) (lf 1925325) (lf 1925325)) (node (lf 139104127639781) (lf 114361021661204) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516071190661) (lf 864774700667502616) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 1144050654123114616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 98417296883748) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 882802294994272292) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241624093) (lf 1116999920575774750) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 9371846795140289593372) (lf 68723839311931) (lf 68723839311931)) (node (lf 105180088500219139439820828) (lf 135803646296134) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445872513900345131196) (lf 990895283926433852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044026257412) (lf 900818890849321012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 7379535393577343860780) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425509) (lf 13960085646) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260685) (lf 1071971073811923014) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3211615) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585067) (lf 1135023667417153620) (lf 61027123585067) (lf 61027123585067)) (node (lf 761933) (lf 16577593395) (lf 761933) (lf 761933)) (node (lf 1144045712696983758) (lf 8781541973183208931348) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 1143997877564981272) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 6420223628153316507676) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 107764152565802) (lf 15101255893) (lf 15101255893)) (node (lf 16712114409) (lf 8781532974780047196196) (lf 16712114409) (lf 16712114409))) (node (node (lf 87421577519247) (lf 1035935127954047016) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714816837451367415836) (lf 9150611967044938924060) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701915) (lf 135805659644014) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881518900173848766) (lf 130855843790958) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3154452519) (lf 1135014320561684532) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 9298059827641410191404) (lf 1630403) (lf 1630403)) (node (lf 9003074083391570215076) (lf 990899679691243588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 1153049062854885470) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1269899) (lf 3457393) (lf 1269899) (lf 1269899)) (node (lf 97318524526761) (lf 1035951072684589152) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 16577593486) (lf 14027448463) (lf 14027448463)) (node (lf 2007251) (lf 1062934181702877210) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845128286226) (lf 954870333855924252) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120705081) (lf 8264916049926136627228) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 13960085623) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 9445804912619148918820) (lf 17114816699) (lf 17114816699))) (node (node (lf 253977) (lf 1008900883859898412) (lf 253977) (lf 253977)) (node (lf 103915996946589) (lf 8264916051025648255006) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 127553282097172) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889525345) (lf 990906279848017980) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 162730472685604) (lf 1116999922454822970) (lf 162730472685604) (lf 162730472685604)) (node (lf 127008023044231) (lf 1116987273641852972) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659625) (lf 1062970467868835932) (lf 128108608659625) (lf 128108608659625)) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 1116999922857476160) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712329) (lf 9372080998813587701818) (lf 1712329) (lf 1712329)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 1117019160754192486) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 114359141818388) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564565) (lf 1044956070164529178) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069845) (lf 864777999202385950) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 1112519962461585468) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 140751448047658) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6644129827) (lf 1035923581135798318) (lf 6644129827) (lf 6644129827)) (node (lf 12953575583) (lf 7822257249148155150376) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 103363622961194) (lf 15369789603) (lf 15369789603)) (node (lf 1157564758855778496) (lf 1071971073677705284) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 963886877818667092) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925327) (lf 1144030862041284692) (lf 1925327) (lf 1925327)) (node (lf 1067481769849749676) (lf 7231970434992514236436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822122132367603810436) (lf 963853892469833752) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 466995) (lf 6641602569237720039448) (lf 466995) (lf 466995)) (node (lf 134705007206549) (lf 891811143516471332) (lf 134705007206549) (lf 134705007206549)) (node (lf 974935) (lf 1062946280089419812) (lf 974935) (lf 974935))) (node (node (lf 121508719730837) (lf 1144021518340046878) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064438813) (lf 9150539909450900865052) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715324264476) (lf 135804451684444) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 9445872510601273245884) (lf 114362364067908) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517413531813) (lf 963877534721294388) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728433) (lf 9150422824656682041388) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081112293) (lf 129754184401004) (lf 134706081112293) (lf 134706081112293)) (node (lf 3277077) (lf 1153042464845594716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11342651527) (lf 3391845) (lf 11342651527) (lf 11342651527)) (node (lf 97318524477583) (lf 1026938372113596502) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 90169483354148) (lf 15906513101) (lf 15906513101)) (node (lf 1144045712428351662) (lf 1062963871201722388) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1253401) (lf 774704907143184412) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 8264898035527627112476) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 16577593386) (lf 15101255881) (lf 15101255881)) (node (lf 9445854497302812360888) (lf 127557308809252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365592731) (lf 1116999921246863400) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 9150620974244193681436) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 129757942800492) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841393) (lf 1153042462698111068) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11745435815) (lf 878307492936286266) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 9150539918246993887276) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777123) (lf 1071964472984059972) (lf 131407277777123) (lf 131407277777123)) (lf 3408169))) (node (node (node (lf 927828394254614662) (lf 3539315) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 864788446912544936) (lf 1117015865977405536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040845519) (lf 135804585361502) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 999895884635029530) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 1026906486276390940) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 9150359765465805717532) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 135804451422300) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 120958090969130) (lf 2072701) (lf 2072701))) (node (node (lf 794655) (lf 1035935128222482476) (lf 794655) (lf 794655)) (node (lf 7084401006900703232156) (lf 9297942726354516951070) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838175) (lf 84671925141530) (lf 8657838175) (lf 8657838175)) (node (lf 70926621089857) (lf 1071971073140834364) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 97318121824421) (lf 1144021520219095098) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 9372062976718496792620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 1062971567380463710) (lf 136904835899561) (lf 136904835899561)) (lf 3506485))))) (node (node (node (node (node (lf 286739) (lf 3506487) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 963875882702389312) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399367) (lf 9372080992216517935150) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 140753058775168) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944616) (lf 1035953267949748324) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912791199944) (lf 135805524885612) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859795) (lf 8117414153830718210074) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 7822203199355556839452) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 135805659381870) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 127555965780010) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 532509) (lf 1135001673426501676) (lf 532509) (lf 532509)) (node (lf 9298023808193998979228) (lf 9371954882630858309662) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 1153006176532693018) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002305) (lf 1153049060573184060) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318601250) (lf 954873081494143048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 745539) (lf 1116998268758130752) (lf 745539) (lf 745539)) (node (lf 62129722662957) (lf 846758097832984596) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 83418980840616371656237060) (lf 3473791) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 136348770959472) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 84665818234906) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 846766893926006820) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361941) (lf 1008913529518686238) (lf 6241361941) (lf 6241361941)) (node (lf 9224227824150620029082) (lf 9371783744745506291740) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846119067) (lf 127556503625796) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653501) (lf 130857453862954) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 1135002772938129454) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9298167911833444024360) (lf 12819226783) (lf 12819226783)) (node (lf 55531981545509) (lf 15570419754) (lf 55531981545509) (lf 55531981545509)) (node (lf 3416479) (lf 1044957172494745668) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877965025444) (lf 1035944471856726100) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794187) (lf 9298276032309361573990) (lf 1794187) (lf 1794187)) (node (lf 69826572574823) (lf 1044938477575569428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 6420178592157042720796) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104419007622332438) (lf 135805256630308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 1044938478649311268) (lf 2039929) (lf 2039929))) (node (node (lf 120958896808084) (lf 864783496760524840) (lf 120958896808084) (lf 120958896808084)) (node (lf 68723839311925) (lf 9298122869240100470812) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344076) (lf 15570960563) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358985967) (lf 1153029268558577732) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6641602578041397330052) (lf 1035926879670681652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151792) (lf 9150449846254446313516) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 134706081079461) (lf 990895281644732476) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162395) (lf 129757943038060) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92369178378372) (lf 3178861) (lf 92369178378372) (lf 92369178378372)) (node (lf 131403384938639) (lf 1117010368419266646) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 12013928590) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 1062977065341255700) (lf 1007733) (lf 1007733))) (node (node (lf 10268893333) (lf 878300893853155356) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9371702679952213475356) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 135805658841130) (lf 16711868569) (lf 16711868569)) (node (lf 8255135803) (lf 8707854084876131860516) (lf 8255135803) (lf 8255135803))) (node (node (lf 999903581552459918) (lf 810742500255236140) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021021) (lf 9298275991627431346204) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612319) (lf 96766956519444) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808577) (lf 1153051258791133292) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745419399) (lf 1008913531397734458) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 9371909854331165917228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 122059750490206) (lf 131407143297191) (lf 131407143297191)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 1026926277485690944) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399365) (lf 9371810779537410097204) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 6936669407425293664276) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 1117018061242564708) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 140749502005376) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 8191237158922709663770) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 1144000076588236828) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 8486285986010308657180) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 135803646214204) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658288700) (lf 1062957271447273514) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 794649) (lf 878300895061114926) (lf 794649) (lf 794649)) (node (lf 8523358271) (lf 6862963506918730334248) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 882795696448110628) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751809) (lf 1044943978355015748) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 109960491827272) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695949) (lf 9372062987713613070400) (lf 1695949) (lf 1695949)) (node (lf 110016382146554406048989228) (lf 1062930883167993876) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321931657349) (lf 878297595049787416) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859460773) (lf 139651063988336) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804037) (lf 114359544471578) (lf 14832804037) (lf 14832804037)) (node (lf 16980549813) (lf 1071946878649974820) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878293) (lf 86870747643934) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 900805694897848348) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 1071964475467087940) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 1153052355081388074) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894341157) (lf 878304193998700596) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 103365905334332) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3383707) (lf 999913479773864006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3293533) (lf 1368199) (lf 1368199)) (node (lf 1062952877965025444) (lf 1117009265149542484) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7315497029) (lf 1144052852273938544) (lf 7315497029) (lf 7315497029)) (node (lf 110621361578709332567834702) (lf 1044942875622146068) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 9297870667660967264284) (lf 1515671) (lf 1515671)) (node (lf 14967038103) (lf 12013928490) (lf 14967038103) (lf 14967038103)) (node (lf 1693423836756623416) (lf 8117450188125295378468) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 6375596059) (lf 1008913530189774888) (lf 6375596059) (lf 6375596059)) (node (lf 68723570745373) (lf 9298167905236374257692) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298154428528259072156) (lf 135805525426284) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099734106334) (lf 122059750768734) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113556504708) (lf 1116991672963498036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 9003074085041039229092) (lf 1153024868230365244) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293467) (lf 1062977070173093980) (lf 3293467) (lf 3293467)))) (node (node (node (lf 109962438312070) (lf 3285391) (lf 109962438312070) (lf 109962438312070)) (node (lf 1071961176731410574) (lf 1026943869671735392) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448519) (lf 13959807027) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 8707601877799440515098) (lf 2023669) (lf 2023669))) (node (node (lf 1515673) (lf 878307490923020316) (lf 1515673) (lf 1515673)) (node (lf 8120639541) (lf 7084324429206577840156) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 135802840809540) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 1071984265669754916) (lf 16980598971) (lf 16980598971))) (node (node (lf 253981) (lf 878307491996762156) (lf 253981) (lf 253981)) (node (lf 106115557073053) (lf 6641602572536254922782) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 114359142563860) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590897) (lf 8707746011679214305340) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1384489) (lf 102263910432826) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 1026915280557473836) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 140751448162432) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 105562445316160) (lf 15637815465) (lf 15637815465)) (node (lf 1646789) (lf 9298194943326812946490) (lf 1646789) (lf 1646789)) (node (lf 7449960491) (lf 1044919785877618708) (lf 7449960491) (lf 7449960491))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 1144039659006836836) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 135801498402836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 127557308727322) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241361947) (lf 783713205909569566) (lf 6241361947) (lf 6241361947)) (node (lf 34638576050203) (lf 9371729701549977747484) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586587) (lf 127555965780019) (lf 6107586587) (lf 6107586587)) (node (lf 141304224768189) (lf 15570960426) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 9297933724652820332584) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 127554355839012) (lf 1859683) (lf 1859683)) (node (lf 1157564759124410560) (lf 999913479639646276) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (node (lf 4094009381) (lf 1135017070347386952) (lf 4094009381) (lf 4094009381)) (node (lf 1679499) (lf 9150621005030519259220) (lf 1679499) (lf 1679499)) (node (lf 139104127590573) (lf 990888684977618964) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 878307490654584856) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 1144050657881211000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 135800692228132) (lf 14295802005) (lf 14295802005)) (node (lf 991351) (lf 114361021792292) (lf 991351) (lf 991351))) (node (node (lf 103914386186389) (lf 1134993976845107230) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504365) (lf 8265096193911231774748) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121531399715726983196) (lf 1112519963132674118) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513900345000124) (lf 999902483181191228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517145063587) (lf 954862086377865268) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744829) (lf 7822257251347178405932) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681093) (lf 120958091378780) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293453) (lf 127558114476124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 1360121175480811558) (lf 1144030862913814612) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 893005) (lf 98416223961108) (lf 893005) (lf 893005)) (node (lf 1144045712696983726) (lf 990906277163663380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429708439) (lf 1144021517937393688) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 6862945485923151052828) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 108863664209962) (lf 14430150857) (lf 14430150857)) (node (lf 16712114361) (lf 1044943976207532068) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218076311) (lf 92368305782824) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 9298185919634883772444) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701911) (lf 1062970470351863900) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 140751448440960) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6912548903) (lf 1144013270727770164) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 999906878946000964) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260709) (lf 1071986469256413292) (lf 3260709) (lf 3260709)))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 106114751783085) (lf 123154631360608) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 120958292705372) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 882802294323183642) (lf 2007219) (lf 2007219))) (node (node (lf 10404368998033204142098) (lf 963856091493089308) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825541145) (lf 8412490002516081475612) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 16577593520) (lf 15101141145) (lf 15101141145)) (node (lf 16846250171) (lf 103365904662570) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362330137) (lf 1008913530458210348) (lf 4362330137) (lf 4362330137)) (node (lf 139100905971885) (lf 8412490003615593103390) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 1062930885450235924) (lf 1843297) (lf 1843297)) (node (lf 70926889525313) (lf 999913479102775356) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1333096278779019300) (lf 1135009370007896122) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486466157489772093634) (lf 1135001672419770412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915945) (lf 1071977667123593308) (lf 136904835915945) (lf 136904835915945)) (lf 3391797)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 1135012668542779456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 15638077641) (lf 8412616123096857378880) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 936838892378947604) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 1117019164512288870) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879316) (lf 114361222987796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564533) (lf 8707854079378573721626) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878299) (lf 878307491057238046) (lf 4093878299) (lf 4093878299)) (node (lf 138001528627387) (lf 8412553052910864777244) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846135515) (lf 114362364092484) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719085) (lf 127558113525802) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11208532131) (lf 1035935128356700206) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 9297996775047603634216) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 107761669537834) (lf 15504007331) (lf 15504007331)) (node (lf 1157563659344150720) (lf 1153035866970521668) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1351813) (lf 3490133) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 963886881576763476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695883) (lf 9298276022413756923988) (lf 1695883) (lf 1695883)) (node (lf 1135037413930401964) (lf 7305757411287486660628) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7822230218758660702340) (lf 1008889888743620632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466983) (lf 8412490000317058220056) (lf 466983) (lf 466983)) (node (lf 9003002017000365523092) (lf 114360215560228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 1071953479344177188) (lf 2040055) (lf 2040055))) (node (node (lf 103364630364308) (lf 878296496611885096) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570860077) (lf 9298113862040845713436) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218709) (lf 122059750096947) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 990899681972944964) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 1008905281906409524) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695665) (lf 9297996777246626889772) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132933) (lf 130853696028782) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 127558248693854) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13490135175) (lf 3457381) (lf 13490135175) (lf 13490135175)) (node (lf 131403519221927) (lf 1026938375871692886) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 135800693047332) (lf 14832738501) (lf 14832738501)) (node (lf 70926084202605) (lf 1071971070456479764) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1677910037) (lf 878296495806578716) (lf 1677910037) (lf 1677910037)) (node (lf 1368215) (lf 8486258964412544385052) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 120952453488682) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 1062963872275464228) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 1134999474403246120) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472891) (lf 9298194926834138529820) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 130857453862963) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841377) (lf 1153043562209738846) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11342766215) (lf 900827140340645946) (lf 11342766215) (lf 11342766215)) (node (lf 97926090784102505085681668) (lf 9298113870836938735660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 1153029266276876356) (lf 128108608643271) (lf 128108608643271)) (lf 3424553))) (node (node (node (lf 927837190347636870) (lf 3252619) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 864788446912544936) (lf 1135030260728823904) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14966972559) (lf 15570419763) (lf 14966972559) (lf 14966972559)) (node (lf 2023603) (lf 127555161243674) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 1026927927893983260) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622761) (lf 9297933718055750565916) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227672) (lf 15570698291) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607261) (lf 15570698282) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6510092319) (lf 94567329038380) (lf 6510092319) (lf 6510092319)) (node (lf 9298023808194401697964) (lf 9371783745845017919518) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838173) (lf 96767359172634) (lf 8657838173) (lf 8657838173)) (node (lf 70926620958785) (lf 1153035866433650748) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11342766245) (lf 900825487919087680) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 1071978766635221086) (lf 128108474212521) (lf 128108474212521)) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p31122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c81c8a3312b601d409f907d06f20dac27b85811562286c4668761156a423c848c1771265423e03a80730756059a3e1c7a70f86038a51aca7b05fa0f141ce8a34a1170c3c843908b120d42363578736a11702c482148218f5a2082843c95b004200440879087211303b405e5087821e0c3c81c8a3312b6293c2238437210e15242a784f7119a02640898075030604a450d836d1c1d421603a9084a10f0c3c81c8a3312b6293c0958075031229ec27b88cd013242160898e14a1070ffc035507d888e10dc03a8141027e0de42a3506b82263a724adc0190022256c82ac4ed09d201b2534c3990645296e0c88a1a946b05e4499495b861e2a9c53d86b505261dd43b4906515622ad417e836d0dd20adc2598736861f09bc187908311a226fc35f895b0dba0c244d887811395256e35189d30eea272a490c6bf0d4a41a416686dc91a31afc35483030db90c3e00c801120d6008c14d801104de1afc18786dd0d4a073435386a3128e29a44688a530eea292a468c26f128e256c35f830f0dba1a3435286a30d4e008c14d8011039a29a452d8437004a0fac33888d115261dd454548d1886e111c2a384c10d7e06b484388d109f628d43af8a39073e41f2468c1ad05d60a6c0108011017e248484288d092430a2c35e80c501360a9471087f50af21ebc4904a69886e009400883eb053600845208a6f035a421c51584fb017e22fc04d8e2294b7009421b801107d60bac1458a6914b629045378a7f035a0d1c15087f70f4e1f0c8438a2b09f64154062809b01c5296e5348025086e00441f5877914b62a4c0d6819120aa13ec51a908787ba3b42836c8970f8529a621b84470a8e009400883eb053600845018a0b141e287c0d6852b1d9e0f744ff84fb017e415404d8e209243210c26247c1a07a1f02187c95b0982111c53484ef09ea0c3c18482cf0596251c17586bf087e01d403990871242415445f876d11aa1ba4836875292430b2c1758921018a0a2c35e807509221a8404d80e30f821f0c3d787a710861fdc41d84c50546127c196832f0af23fcc4f250878d7a280c50588b509221a8404d80c501c61f043e187af0f4e210c41d84c50af2127a834c59b0bd9416e44b87f693771bd43a94921859e0b2c03a807302ee058449048018f5e2004163495b8d7e09bc00c801113761b74187906904de1afc4dd86dd061e0c2482d84e312b5416e13786bf13761b74534c30f20b51f7e44387de90c722844314a5b94a61de450149bb803200443548a5b14d226ea52dc0110032296c534c4e309ce01b252dc0230d52004435281cd0d4e1a8c4a3826f088e10dc51e8a5d14d206b48418a5b0a8e42162958ee492b7281c45e819114b5251e137895b12ae251c4a6908389f2410a4a3c6bf0f021dd44a3895f0612420635186dc90eb21dc43a507f873e1ba483ec0c90ea541ee00c801120f313dc03550778f021da45114e7180ea243c49d89ab131639c44fd507586e6050a738c0f3067a087473850738d0a0b92539ca5b14e60fbc51540c9888e10fc03a8073004a008c00c80110ada03240b050718d660ae2822c01900224112837c6c107521d4c3aa868504be0b92836c1610ad941ae27c906989ea01b2833c6e90e66090439b506594361e0453d506387de3952830c41b090d1f163d587c4a0bf2ac481889f2a0bb0a5436086f50d15416e00c801100d94166169868a92cf259c0d581a91385259e4bc81ad12cd415e14982b485730a4c15c5055917e23443bc88b4a0a73d0c3808f3ea0a329741ee8a3ca09f0064008904d81da01b2752cea5209708b411c8f00a09308ec77b4ebd87220874371831b851a0c6a752cebd046a3a92823c42100d509be210826ea08b108403650438032004403350418eda285a81fc4f900d940f64508842a0771ba43a8426f803209ba81cc01907fe09be008806a84db09b416c826ea06f067c0f6503590521ef643787bca0671484083473d852a0c9433c82e485670a4c15947398e7a19c439c5031852a1bbc1944ff3852a0c8a2ebc6ad0e75174636181e50b3e17aa1e5c5d10ce6175a1e3c3cb05960f1a626c42d00f23fcc4184c27984e312c3b08c4ca05f1ac42e6502d8f160e7c3a9502b877e0ee41725029899a0fe2813c869104f21fc41343fb87aa0fea812cab514f61db450d47f390ee1fca064c0cb019215b4223802ca04701cc03f502180e601f403f806b00d2035c1d3830b1fc5407e44787e4a03b0bf41e2501b8f6a4066437884ca02f0f3c2d483e0a02b0f3c22785a900760f823f5c6ab0d151e8e3d187eaa0271864225501180760f3c1f081b5201f20ac3ecc8570fb14036239847504e5402e1d382e4a013186431e500788ea121a802c7090c65400e00e80152003085c0354fff8616086a7fec307079120be447882e9ff7007400a806a9ff322844004ff7841201aa7fac7e51fe7223c3d84ff1842201aa7f7c45d1fdb11cc24340af87561ba40574feb911e1f1a7f4c86b10ae1eda7f3c7b30fab21fc3ea448d88ea01fa245c48b085e1232262c491098902be36085650f0a1d4a054c0a9015e00b27f2c47d0cb93f8e36181e105c93f861d286f5064d16be34e86270b5d3f7e36086531fbb07a42f74fdb83c217aa2d7c5990b5d0856174828b035e0d0c1504203842a080c1724fd985d20cbc1d945db8b32176a364c6b70d91) (ReplayFast.packedGroup 6 0x29dc4e589ef149628bc545894d07ba38fc4bf8337035e3b0a520ca411c7e2534505876b150540e618686a30d7e1b742fb86e90e6a296c24b84c9204b1d4c85c8f6f8752196271fc27b04220912520c011086e00941f2807520621124011863d039e1cd471f86e90ed2262c54b8a3913f6275c52b83370c4e0f747b749d3948229dc4e98aa694834194520877b14153b2606490251d9229ec8328769060a391455a4ec98192222c520877b1d92282a812c0c914ee2a9c3bf888b142e3b261828e45873e0f1271fc437089218f44f289bf14ee29bc4ba81af066e189c7644a418efa1dfc53b4a2b8022008c0e78025086e0fac03989bf14de25d45208a2b07ba06bc6c74a7381da02fa0b9c07502e615140a149a1929a282c4d08a82929b41dc8208aac82e71ab403a90310192112421f843700e600940118173129a1ba439b8735094a296c4838aa720ca0c141cf83c304f601dc4c14a5b8d820c3436e85f70bfa168431e868b05a60b543a8865904ea09a24a6c0c9088e10fc0108011129a409435f830d09de13cc26c86dd017615ac2fb8e4514b6282c4d0c76b14ed25360648447087e009400c83051342253435f84ef09e6136436e83f90ad617dc7228a5b13ca26fc47c88bf14e60ce404b8e3e9c8b10fc00c802507f227ec4eb890f14da28e446a8aa30672025c1f78e3e94b71da44648a611396240c4f780970aae0ce472249a18042004405d84f3129b29ec55a8769154d05ce010801102e6253405d84db2072222a4a6c94d0dd2222a4a6c6ad02e601d48188735111603241828449087e10dc01280190d820e7c3a98751078609e413d86590c7a07842fa9069205213c484d894d12af1dec47c807712e925364d088c913de240c4bf821d012e0ce4713417394b64272064c0c902e6296c4a64173819225343b2877b02e641ec821830712ae2ab41cf83c5065a0dc41b6897f0f52426a84bc6b70d26131436690ad108525360b9907b208603244a690bf212e0c1c1cf83c5065a0dc41b689750f5226fa85fc0c920f64276505877d14ed3fe61638ff90fb5257e06384c492b7275c04e8a56928f1394242488b9116425a0c2c1e90c1505ce821895b019241ec0b9818501da413a0c2c8f90ee2242a0b9c95b019241ec0c2895f00ea050c196836b06de251c3d4817292b7032483d8185213a0e7c821830712b60f12852c3a5214942f614580750fee20ec151849f065a14a40a147ff85161a54366826f05451eb63d687fea1770a2c15150b98d821ba43a750b7912e20ea83dd07b208542d603a836b027d1f163e280e2a0eb150c83a50b385260db417e86af056d41d603a9074a15f28e43b18a2e828b01d404c90af028a23b2857c099013642ba858c0750042004405e80bf06f2050a82fc07500e6058c47688b502da24724dbc075028205b447648e5936e417c47250af91da0de44d850ad9142220282ac2f90d6e4152855ce1703f11f8643b87e0a1530f241668268a0bf026482f50a780ea01cc2b28162a14b01d4851c2950dea0caa850c81f110b221c442509f875613242b6509da13a2a0c3ad8a7ea13b1dc43b28ab8a13726fc3bd89caa1331aac39b509794ee1d8c541488b8ef61d9455647c58f8a222a15dc293057529a603a829514d1424e3748734a0ab07e43668e178fc221dc4444ab185260bf415b4a5b8ef6274e3bf8a1692b70cb422384370a9a06141b7817312be0dac4ad495f929a1dc44af495b8f52251e4df877113a51ea617c86b705161a540d4830f8d9a0a84137d05b110506160c28a7f0ee6282a0c2c7710efe287a0b9c9750ee2261a064c075004600441378947061e256c4e7828b05d6385c29481730192061453d8a5b09661514257813f15620cb434d877914360dbc1ae8983038e27cc0d486e305421fe43d488990e22187c31583cb151d296e53d88cd088e10dc03a8021002202fc2a3813f06e6296a0c2c8cd00ea01cc2c0816302ea24ca064c17300ea061470b9055061e256c4e78ab1128e09bc2238437004600448498983038e06a484a8a7b0a8e1d7c3bc84db156a286c1cf80c90afa3ba284ac58d1db9424e0b9836f061e41545588a1b0eee2a9a82ac30f1c2e05cc03a80730a8629ec82a8373143640940bf8933210f032c1d58160a0ab01d40b9818581da04fa0b9c30f120e385c03a8073210e415453d818502e6062c46689331436423e065908b873a058282ac01900224152843c907088e10dc03a80730a9216040b3c16302de24ca0b1c16305b6059a70bc30f00ea385c842c14120ff241c827c12520bd385e70b904ea0731b0483f4e17812a385c4a3830f12b6273c175828b00ea008400884f109ae233405d8a6502860314196903906e62ac434d82a30f871f0c3fb503989e223342748a5b14f5385e4a3830f12b6273c1758075004200445278e1720722ac483e80bf018213dc0a1837320ca2a9a83ec0750282241c04e905f8256421281cc9cf149e1a8414580750042004481c81410286025405f832d09ee13941518a7b14ca1ff429584910f5620fc24f5039949e273c0108011120e030404e85312109385e137830f12b6293c4e7904f00ea0504483809d0226385a721c907139e01d4721834d0672417a721c907139e01d40108011119a02ec04b8e0f9c1e0484721495b861e01d4843890721160504845830f210e)) (q (ReplayFast.packedGroup 6 0xfac45e88f7147a414404c8e528f5f192c323899c8f5713e427b8602895341d403a80730042004405e90b3095213d44998a2f02c512a60108011017a01d44da8a2711e222e404d81131c35060e21f8025003213041fe843700220fac83a802107fe180c27c80bd216612a41f78647030512a64ce89c7148e2314325809b091f0f7472943ed84f209b20c1c0751f263a4c72a83dd023223ca0a2c18302e60324224843f086e009400c801107da051448e80af14461d8c50d86010bee13ac26f85fd13fe0fe41f28a130caa280c5038a0f07de191c1ee8f92828b0fb40c1817301921124223843f086e01cc0128023004200640088149028a286c30085f709d6137c2fe89ff07f20f945098a03140e253450783ef144615d41ee855d1f1905161f6818302e603243b18a230d821ba40a284d5140e10fc00c802509d20fe44ff84ed116a14fc35687330e6e112421b8021002226dc254848f145618f41bb80ba891f17d431b85c10b66284c4b6868b07de23920a2c6e90d8211242238437004a00845018145140e125c063848f0aa6160484b82ef13621abc39b873306ee18f414984cb8b661a2a247ca03028a281c24880250042111c24b86930d6e01d43d5897f0bea17e43578a0f13fe26c41ee82ef0d9a220c3d3883b093a12842948095013a050447641458d261ba436086b709ba13842b189ff116a1d4c85c87ab05f60b6c2f085f50d9a134c5078883091e0f743d3883b093a1284294809502890fb60c18173019210dc01280210022222c50d86b70ec6288c36086e9015e247426586730d1a1ab435786ab140626c41f58a0f05de1b3444087af10861ffc3a987ab05b217b41f6895f140e137427089ff116a02fc1ee809b1c9d257e0638491098d1ffe2a9856312be281a265c0af123a42944ed86e90d82222c50d84cb05961ffc3a944cba14a276c37486c11116286c224843700ea009400889bf13fe1ffc3a987ab05a60b6426583e713a6283c2a1853f11da280c07983dd1d211ffe35b80750b021cdc19689cf11da05041bc809513620bbc3ff4a3984de42ea4e7c07501e604ac74e49bf89d213dc45a89bf0b0242c44db49bf89d20094010844709ba125c27b86e90d82112421b87530f560b4c16c868b0b36274c2a1905e91171afc4e7418382e603243be888b0d821ba40c189cf137e13a427b88cd145e1d4c1d59090945f01d42c090b12109274e3748737145e1cca4dfc6c10306273c4e981e1137d28be31e824320ce086a265c43f004a00642cd90690d16132c1fc49bf93a61ba4360843f004a00648538933145e26fc1fc4a2f8bda41a43398a2b02e2241a515c449086e01d42a181430e6627ce1bd863c93a71eac2b189a0939f0c3484049a1803210fc1fd807314662a7453283ef1bc5060e37486c1088e10fc03a8025004200640c186ab0bfa17d42ff8a33153a0fec3d585810ac61ccc53286370b8216cc1f7898311ca1a2c24b84a92109239665e822d19ad060e3748075030613d427484f70bf2293c46687ab0b02268485881410d5e41f447247ab8dd21b04224843f2049060e2248447087e10dc03980250046008400c894d0bee28cc0c190290bc242e20c1d0a513e60a3454786e9030619d434686ad0d5e293c4e783dd065e274c3d58543214e241c0b8893293a71b042b1875305b6134a3d5ca4f00ea299424889d30ffa1eac41f849d0942049c04a8141120d274e1748075042a0a8c4c1809d120e0dec0a141838dd2112421b89d309da14fc46687370e6618f41bd8183120d274e37486c1088e009401089a10ea625fc1d58497126626fe2708177119926862248437004200442c087370e6618f41bb837b018241fa4bfc6e90d821d4c85c82d30bba1a2a4a6c6e90d82168430186a309d6137c24b8a5b0d161ccc16985810ea5222e3b5877d02e60324224843f086e009400c8011156a1afc18686a30dba18042fb84f909d6137c4ab83e714720fec32a8aa311aa295c5368a970d76166434e849107de03141ee84c71f26210c32f87af10b616b20b9c173134210fc064817313a60c3435f86a30dba17dc01284490046255c2d08073129a19641d481dd042e09a20b9c0c9060a05cc3558957137e2a9c4bf888a937f032418281730d56255c4bf888b1d9125fe224843f00e6009400c86c10dd20e7c3a9903b12ea19640f085f520d2102c814497583ba09e413449578d7e17f436e417382e60dcc1b8895712fe01dc4814957819205cc4ab8a77086e11241b8863d00220db401181cf06be0cb45158975137e273c54781af0c4e3b7a4dfc77b13ca26fc537828d0d2a28ba53bc43f086e106c241497593061dec4ba4a2b819205cc4ab837106da0dcc3008a77002203241828447086e00641e4839f00d213cc07685491456413c3b4890e94ef085c4abc37106e60c1453b895714f71afc8404a7794ee0624481495792ae29ec0c489069d932ad43b48a7a9c7f10fc21b8a83883a1212520c209079528d6252868a945f06bc187c6b705de0c3a4a6c6e90ea241643748447087e42e484f875082e703240b9829305fe1abc15a81c1037a0adc2248447086e18f439c873509661ba42a4888b016225344e98a351199253610888d082e701d481880c90892111c21f843700e600940118021002205cc76486bf061a1a8c36e86010bfa0f9481c82111482) (ReplayFast.packedGroup 6 0x21ac31848e9808a117c25d83e491cb115c01880791fd218ba470c85710d515ce02383e88adf15cc21d856e91bb10f4222856c91ab1b041d289ba8ea71b043a948c58082105c1f448b58dc21ae43ae864b0e8520e614980b106020ada3ffc07506470a5419142a9855203ac05d47f9907210b2191c3a30645162e03987ae828b09a40f48654803323dc3ff8145003222d43fc893711ca162c46248b58ffe05143c888c5078e24ec1b8835f122e24cc489821d12351ffe45a816f0ffd22d646a81450032237445a89031275237646688dd06e61e1c1e348dd82fa29fa45ac145003241d44d388e51266162c1e3836f06ba261c10e89f68fff051400c890b02fa24cc47c8791078e24ec1b8835f11c2237410e88e88ff3006403a807302c624ba0a2c7ff088e01d403987f902c6051421f88ed0ad610dc50588e5031e121427288b48fff01d403987f902c6111c0a2843f11da15ac21b88e5128e1ffa476c8e511e21fe600c87f91016249447947f9828a111c21f88ed0ae223543fc891c828b239447b90a7003205143c2858b125f235449b4145828a23dc8538925803224940bd8936924b059c405414591ee006450f8a170f0a051440548f79c7e2392479c167143d006647280191c7d236603a8073073a035c0b048cd888e01d421f80730ae215ac267908a8033006447b88d4803323cc49788cd123a24ec48b83c711ca24cc00c83c90732246c10e891306de23642c689248033004400c8307129b0c14033493b80e60e6c854493380e6366a497c8f3119a1bf4224843700ea01cc472858b0b222354492891d11b2050c1b7892f122618fc3148dbc924b01d4089812b1cf50c7614680f30639243e146831c9207162c47248f78b0e2392462c07500e62312466c8cd11e72394478c07500e6161c0b148cd91da05ec46648ed8b26239244fc8a1113d23960398db491ab01cc6dc807500e6053c6bf48cd90161ddc49748c98d7e0c3436e48c5873a0f241678160917f03dc45ecfeb0f6122e63dc88191059202e0398dc08bb71aec2ed47ff831a064c45f47f982f6064c49247f781da01a23d5c8870ff11e9e04d90ba87db228440542b5837a0912151c0c7212d060e0908e1082e707842f6416782e603240a28167142e060c27584ed154e23243b38aad015e05dc4974183828a03240b98167142e01d403982a30b02150c0b1818312050a8e03a82a302820a8c0a280c902e6059c50b8095149601d40a190b106f213e427089cb154e298417486a10d6e124485e87a711061b32151c145019205cc0b38a1700420044481904f017a13e45538767155a02bc0c1c171125d059e83a890302ce0a8c0c18739060a112421b802100220f1482782d301821abc15a418380ea01cc0c142a3a0ea240c03a8073004200441b680c1209e060e2c0816302de24ba0b3d0751206008400884ed0a7e0a8c274802509da232429f86ad20ea240c224843700ea008400890310e6e1ce44f786830d0a0ad405d89cb097e025c19c83e70b7e391a0a2c1730192112421f843700e6009401080190022051483a816709d61ab4276853f09d213541fc818307da1cdc39c8685056a02ec3d547af873625d215ac30509520ad40de863c8f5741d43ff853f209d0fb683a87ff00420044151c36d0176413a0c1c6c10dd20e7c39b873312ea40ec1b8863d0cb217d40f0906882cf03240a2830502e641d403980210022059c36086e9073e429481689750b0e16041e2837106da030482788e111d2237410e8da082cf03240a2830502e641d4224843f086e01d40128021003200440c1888b02ce0a4c357836d216612a481882b5017a06f427b84e10c7a0fe41e383c50e6a09e40fe82dd073a1a042f68e710ec626820b3d0750ffe01d403982a30b02058c0b3876302de24ea0b3c07500e6059a151c021002241d4060904f0ffd060e0b9814520ea0324224843f004200440c185fd0bea17fc32a84a901821eac3fb83ed1c861d8c15143ed80ea40c403980c907da05cc83a8581078e058c13d8e710ec61eba3fbd0750ffe0dc43fb904f0e62085c1088ea48fff241c3b1890e8f5703240a2817309c21eac1b887f7042e1ffa421c5750b291ffe3d58305088e10fc21b83c9073a15d410884870b2a1cc475247f793061d8c4c547ab842e0f1a254c6ab060a0a4c1b681c10569060e0648145060a05cc83a8437004a008400883eb03061d8c4878a57152e0a8c27b90af07ba12a406082930d5e0db415a820b078d12a603a90b312b6123e0898e108547295c349890f0d6e01d40108011017a235485982fb0132275c366828b11061e9c3fb82a3065a0ce481889fa830741d4224843f00e6123c25486550f560fb43d7860109be05bc21f84490caa41d447e88f1121e060c47b47af8042004405e8073156a293c48388cd0f5e02646bc44a9804a10dc00883eb20ea01cc01085f70bf2293c547890714660f7425480bd119a02646b544a9956a0524223843f00ea138453285750aba044c747448f80ea01cc24785f712660e740b18161019628ba247c025086e00441f59075089210fc03980210caa0fb43d580bd21661ffc4d588d513ae295c54b8aa30c92026c24784a88fff41d401080110f5602f4859843f00321ebc25483ff07f6180c26f87ff0306270c5438a451186026c83147ff8042004405e8025086e))) (q (q (ReplayFast.packedGroup 6 0x5e405050bd81de0ada858c04b126d42be03e902301d6039450fc3a7143d42b601f804b1fed42a67f5850f1b8a012c55a90a7829201f271fc57b1c7d427e293844aa13b04e4045810aa137042c37b8324a123146c2a3508b8292020a844c1bb005942164879081902619b283fc14f0a2a03da7bfc457024a184447286330cbe1bf47bf907d8b1e151a83dc25104ca3df478290778c2e0882836c48100f927fe0ac89fe8deb0e9437a8324a0d303ac5095065803a0732831c8010fb607e2448c0ed1121413601e904ca0bf00fc034505980b60b92828c0870141410632f870ea077022c01e90398966422281bc4630e5612f42a7503383ba09aa447c479111d40b623085bf149532f601f8cbc836f06dc01648a189022282814c8b907c1409630e90218c361a2a7f4c4630c793f860e381cb0b8e0ada7eec9fb0d1618742254831906221527edc3d308c2112a74ec4611d393f6601381ca942f285c15b4faf88c6171c2dc8fae9f6b118c31c89c78e561c644fd89c70d153ebe4fd854d0a921c6451a43a18742208a7c6c619047e18f2749c44d1d25124e1e983e707ca112c2db85c50926148c3454f7188f6408a53fc14914fd3b2620b80689d3b17245254e9389360f7a747c6fd0c71132e2de84ca9cf710bc21e863c9ce31f342164e558b4618f2723c61d0c3612d625384b50d15390e28780fa9c7f142429a4e1b8b8218f23f6c041096e1fb2689c22d1e09335e3568736954f2a9c55a4cbd8422019a55ac087023a03da37cc6f9064d2ab604380f68c471bf43194621893600e422986230c4214ec4268a56954f1f1c52b4aa3803601a254ec19904412a1e24c87ed882e0f92006c7f90fda0034110804914ff094403d4a6594ca088253bc8490a6929ce24c83e494db284c0334a658fda1fe2530c19f0059296e40988a88b9704c401880788b7716ec2e5868a94af126c1f149479fd6143c07b8009100924de01f820900cd22fe04581068977117c02284bb07d522861329022912f145442f489588f6015c0414891811602f2447c5e107f5221e20683fa90fb080410982e490f711ec02b807c90f3117c52548778096408242fc031117d0c3e34a830e90b311f44a3474588ee40a21efc3cf07bd0f8e1e783e287c30f3c1f044c58d7a1312367c6b70d9d1b2e35b86ca8d9b1adc36644c78d7a131a35cc6b90e891d0e35c874287e30f441f843f387a20fca150c28b05410a9614582a4907b0e2c7ec4823852a24da409c82310251f8e41187e29067221c4194803910e200a40cc8871079003640c800c8fdb20643f647d190321f423dfc8190f7d20c64488830908f2164423483f90b220fa42ec87710bd215e44b887890a7225c44a4837912e2172406c89710191fbe45087ee902f215c40b4805911e20123d0c88f0f4120d644788528cdb21f4336483390f619b2216c835085920c6419842c900f20dc2164805906210b2163c807058d200e40282c68f4b200c163400d8f4a00323d0c7a10019293e03a807302c5292e02083e6918b0f4c46248b5872e22d20b9c6c302e5291e360903a92af0c344ab457387a615ca490c5f1124128f6361906894671b048164a2f80ea40ca084c0750211041603a8104821701d4085410d80ea04321fec3d507f90fde1ea83f680f701cc03d408380e6020a3a7c6c10e9d0cae14a832a86530a5419447578d821d5a3a8c6c10ea1041e03a8106892f0f5c24b46dd8d7e1b721f2c3d307c91d56360875481270a6404942b785260ada2f6c6c30bd928ae3618fdc8bdf1b0c2f745e98d8617a210ac69f0429289e3618fda8bd71b0c2f543f987aa0fe22d0c3d90b410fae1e983ea87d30f4c1f443e787a60f9a0d2c297034901f6039807c891b01cc24644d38d8a134a03fc48100fd240e33f890291d30f4c474491388ea244a0b3c75902cd03263ac80c8917f046404388bf00f127ee28f89fa9447097481b4a1f84ba0b92438c85710e12686020845f07a612bc4d04a1b8c263c1250bc0430395284e026804f05c9282e2108f78940f409c3174071842e01be037800f00e1164622d85910911074638485388393074400a81c880ff01cc02a826700fd280e17e8307017527fe0aa82e493f71474345496d92da11a42358fc293ef108403449ef84320b924edc7a30f9d20261638823101124ee3cd893b0f391f2644887c893af1834305859b0bdd274e1e9845907c9273e089812b1d0d272e6898d1505c9271e1eb844a937f3dac3808f7090df0a547f0484d909a21bc41446f38de61d4a4c1ce6709363ea23f2c9830fc926ee025803d00cd0c9e14a83a3064d26de2bf8538936b0a5419349b18afe308a4d5c4b30a8d0c9614a8324934f0a6c05f4865910e219243cc8790cd9268620b83e4933b032c1d38160931712645394987803a072a43fc41f09151eee43f87ba8f8f1f1c4c1c88f104925fe36c879492eb012c811408180e602024b6cfb508da3eba41dd06d1075257e20e848a92b700a422549478e96196a49dc6a30e7524de37783249267112c497c3d90d15249620e806a923b0c1c1e0491b8af214e240ac86f10291ee640c87b88fa721bc3e9491780ea022c819491380e6012c03e490b8d8a1b042b5490385aa1a242f547cd90de1f3247cc04100d923de38b87230d1523ce470884e91e30a6414b802c91db3fa4318486b90ae) (ReplayFast.packedGroup 6 0x443c7118e6d198e331401884551b2e3b74489804b08ea12341d382651d5a3bbc30b8ed722120104768849b090e1174776802f046a050403c815b0f6a17147744ed792264254772910f1c4639b41ff8413080e3b4476b846b2209425684a8edd08b6365c541c4751505447608590d9020d446e23a848491db115c4768078956b143c55a5119883a3fba88bc251091944562038484a2271f4442851118f6201e2887cedd198e33146cb8ebb007a012c23a891320460e9c20e9108a20f10740374e6da20e043c6638cc5022604ac7368d971dba3b9475d8521117e11d40ac910d82aa12ea883c1251c4502863098224805f3b7423a804b204609447568613220e00bc020803d1da2388c227823500f21edc3d987a30f760884003841d22163b9424d80a101ba01bc13c8275031a2bba885c45b0b1a1212883cedd08ea012c8118913074e331c6629107221301a403580cb10f9441e20e8edca20b05241e787ed104a20144a385091cda056c774510380962282880c40b00da139c1fc47c38f860a92321c6910d9118ee31d84350c8528ce3748563146543fe2928108a1fb00b447881e305c9402e342867903d2402a87dc3970e8510362068051111d43e61e9845f089543de37487850e6543d634a86cca1e71b9448749b5873226d2878c6990a621c3a877c36b07893dc602b8f70a1db1b843a150eb8d320bcc1a387a6a1d3116452550e786f220e2872c6af10710c9e07e8326a1c71ba43a950e188ba120a48dc509123511f628d847d08953f963a58fe4a197163c86550df845201e286ec4972049237646e856b07561d4286dc7e10ff527be4f788bea1b30e8c41150d7888a18f286ac4450a91434e36590a10765434625284b120494336290810a8a6710b480c8532a0431afc30246eb8c8618f437590208973082c11f82868957187430d84b909561a2a865c7250a8d06ce0cc81b2a19300ec3f29016a17f006c03650a985fe01ba84fc52502d1405e2279016a137141c085508ba136112a83fc6190cb53dde3598f76a0f70944111503984a2422a4fbc0ed13ed40b637789b4a01f03b44dd4fdba01e06ca7bfca1f02bf057c03e4f7d807616a41f14f7b8c262012268c4d107f13de6210806e9eef070c82b4f75883240b27b9c06901d21b9a7b4c61304413cce10881cc9e0b102c43b4e41889a39041ef487788f6014443b4ec580a20f5420587449d27001c1104e85889a126c3f68e41909a38fa6e2c7010afe14f2689c2ef0d9517ae3f283e0899b133468685eb07f9343e204888e9a1b0f5420487449417021c83f49ef8746042a3f6c0391d25171680c8e3e8b6f1efc3fc45558b6e171434544939a1a343c6e2849308f61fb42aa810f022604ac7428f75011628bc0aa815909763cca3f6ce41024a15566e2849308f615545058f688aab3714249847b00963434020840110ed12ee0258a1f10fa1552249c493024a390401e81131d0a022c0958f75021e40e2249cec5034e371402580731a1a343c249803d0fda27bc22b845108aa3dec7b48f7507a612ec2e285b713f63f6c812808d005a06940f1902293df1fb44f74a878b02151a3f6c493085e2a1c22887ed1ed12a1e6e284811efa11fc7bb84671ee60f447628d131eea14245434d13892600f47b98d131d0a022c09c90389a2737142408f7d08fe3ddc23383d11d8a1454543ca871e0931363dc8078950f00cc1168617189929ce5398e3e94370b942aac0eb1375124e2aa8493141711444f7cf331d8a27bc0cc8f0493df3b140198dc50096408c782822d00f23fd483d44939ed201042aa84931b8a3434687841712663cca25ac04107a6118452583e50b6e391c84f84b49267012c03e806b02aa056443e45559c82371423f8f770aaa3dd422a85090af624cc7b4849b0a6a21443dc8a0b0b9524ce6e2847f1eee3dd42bd850908aa10bc0208a870a6a21443dc8a1a8aab39044d08f69126611442498f7307a2286c3db87b10f6a21c43d187d30aa91b9e10289ee8c9f03bc07482e48aab3de42108a0b1b8a12047be847f1eee119c0788ec5009634346878f33042e400c03780dd01de03a478281990c2e0894110907b100a0e44373807b050a243c0a48159075e0f1440882e5032a1d6443a81ed0aaa19942ec864e94373b1401990c8926711446e284811efa10ec2178ec5006616a411c80790f6e1ecc470882707c612647bf44939c823b140198e85027e021c86584931ed211444998f750a1e126c505807910be1ecc3da87bb203242fa505cd131d8924ce2288a1b1eee37140398d0d1a1e282c4998f7a94373b1428a814f219924ce28d84630b0215242a684b1094a1c648128932941711440438ec5006616a411c80790f6e1ec43d988e11fd6209c83f83e31eee126428d85810a961bf450d86328927432c50580871b8a01cc6868d0f008226847ba8455215211841f28a87219e3ddc7238492a19f143c83f857b1fd629da854c45521963b140198f7b047201e485487b0a197282c0438ec51b8a11fc7bb8515029e41fc3e587bb21963da422890cd9a26217a865cdc5085e3b14019804b00820f9424c80a101ba01a2864cd1300f1431e28a90c388da2012857c04b215e42c243bc3f910ee0fea762d0c31d894316130807a943f01f450f9022a1873ccc6e28a0b215943060138085039a0a6c04f50bf8a6a)) (q (ReplayFast.packedGroup 6 0x10fc039814504d9006654b86fd089210dc21f8251072e2a2c32d86390c9622d445387f301860064008827b077a25e4534862913d2087479540c3802225440ea801904b20ef453489e9043a030c4bc4171914a059e44286c8802300440b38a9302ee05c454b4177802203240bb8305073e0f240398011019205dc3d78999214a27a40b38a93089210dc13d89790c822a2c314821d1b5105de00881671526283c3bb8a8a82e31d7454540118022202a011c17112510046758897900e60c6411e8dcf1d6225e418c823d00ea004401189e9234646047f983290ffe2a4c50782cb0ce224a41a482b711fa02c40bb88c28047008c18a8e0a8633008c758897900ea0c64196899d141e29744e191891b0e27a419a831506662a4c47e90e5208a3a8a6c3c075230d267675889790632008c03a80731e5a27a418a8d8686333ac44bc8319141e36b4120899c9b5b3ac44bc8449086e093424986391b5a3e1c5474f2d86b629a218cc31907160e3c84743199d6225e403983191386061c47e83751b9d382e03a80731b0d0c6603a80730632361a40ec4f301750c6608982e907662074429881f0f56008c758807311fa382c0f78dcf12f20d8c1bd89e915260c6434d82a10e1a42ec387803308ae172c7f381b29c1723f417483b3103a214c40f87ab075e008c758897900e625448c28a8b21a62a3c6d6849304820d8c1bd89e91526382c18c869b08ae0a8485d870f0332172c7fa8f689b5b10dc21f848709ea1222011c0731b59004601180111386073452e827b141d3bce1f687f49d63202c1148ef31e5a46ac7584f2d9de608a42248437047218f47964d1387661a546894ef39de610dc22482290c793bce114822d1de646ac4054ef39de646f611a8eb094bb0cbc52e50d385e21a543be90d2a3771a3c36551b983aa07ca8dbc69b217546ce1bd8543216b01d40a188fd0666273a847c9e9214a2a5a83ac6950541410e17e8ff98d5e415a7c3c493151610dc21f8489090e41d43c888fd1f0e1d8c54b80af20853e1e20f8f8694bb0d1c4f491a315252366011801112f2073c75241f1816204fa061c95100ea008c0088073133a069c0e683692302092c4f48277051a26640ea8391211e24a446c839d02c2297406180cb0d7a230c17b8ff903e1423e0ba816f216a230a4cec249049a0ed41b788fd133a410e0b78928933b01d4039816101960604461496792a201d4011801100e6072c821899d12ce423c494496792f246cc4b3816f216b23f405890b4933b25e4008802303963a948218a0f04fa26748dac17b1251267603a8073133946ce0398d99236308d46c451af8a1e217a8d6c239046a3aaa8d5c023002246a610481caa34f227c87651a58c961dac37290faa1430ea43aa46b98dc21ae2833c6a320cd344e8508d12a34701d41b29030a343206c44f8742a03f407c7f58223043e10ac00380faa33f214c441519d9fce06d28cdc3a921c5466603a807302c6111c21f88d90f221e1c2b542df85be09ca8cbc447086e01d409f81430172151a8cac6e50d71464e17f86b303820ae28c8c6e50ab61ae2447c405111d463e1ce83c4a31b0c0c15b518b86061aa482b5189889210dc17f81bd049a415c35986af0c71461e7f98329059619c482b518584a20a128c1c6b501722ac28c0c35914d145fe393863ea2fb1cc431f517b846a45e622b8078998b0e9c66247f7807a1fda8bbc30b05c945d61b783c6a2e700fc153820d038d45c6397868a841f0a9c10781c6a22f012488b516f86020aca8b6c013021545ae0bb8350a2d3110c0165167846e01e28b2c0ed00dd458e3548838930f003c4c34f0f88de101c02883fa885308b4787442780961232004c427001210a409183150f9e45863d1822482470c5409180faa2bf0bfc159515d855a071a8adc1ff033e071a2e3c08901ca02fa2dcc5c70b721a2a86bc43321ad456602083e892b70bbc15241f185ee07c2190c0750a4e0c844ad515788ba121a8aac1cb03920684157868a900f184c1198315085a201c3e687a301f6001c05050178076405c41587a311c216a42278199045e184c80880a10c660a6c18986fd070944f62c3913c83a304b42bd850908a6074243cc41510f14456237858d2229454e2c3895ea2a3164c245514f8b8218ea2a8c55100f14536393863aa2970eec1038286a293146c865c4632195451e06384c4a0b3016482c514583e61b3670b86cc893f124424f5143873e44fa8a0c05708f60fe289fc3070789256e4ad810aa0cb003c832513d88e2121289dc26f05490fae22f83eaa273117c02083eaa26f1cc439785cca26b1a4c36551338a7e1ab439951318aca44be1d587548b77365c6ec85a91c05011e2dd804707d53e167c28f2504763c1a7c2c23504623e1245ec087006203ec45e8078a25b08c48248f009d4f08e411a8ea6a09308d48245125816e4492394c7290a9544ae3ec91298f6e01e2893c5b313f5034e069802ca24b1ad415c512381a200b2890c6e121da1c3c42988a2a23f2bec57b862515fd443e34a8d12a20b2214439509587da224a7ffc6d90842140a774c6c30d82195276bc04301753b46509806c9d77056c4894e6d8242143c07b4551a03614d22a5c54b0866154206ac0d5019601a2663c06900d607747ff402f805e3aea662c06900d6077432745c5909214e2017d0951dca) (ReplayFast.packedGroup 6 0xef421e8471201a18fc3aa81e906be0db46044289844e31bc7f7841f18fd089e40a822708ea3512113c04b20460944144910318aa0a341478451006a33642498d510c2e089c118812919393026146828b181a302c3238c08997f012c039887d00c6448a657c451006a33642498d511a7208c47ed812b193b1e8c89445c58d56174a144c8150512118c398863f087a31546a24289902a1144144842f087a11d423d847f0c7e32fc66c8d391a6634fc37e8617025615ec28487af0b890a2640a828918ab10748ab4a8f87760a1a144c04b2046094403e83a705120a341478cbf18aa336469c86170256089c3f387e90f761f345478e0b193a44346574d5f81da42c265fd1031abd2056146828b042e0a1c1d78951197e361c2498cd904623f6c3f4881502520d427bcc2171ef1361e8818d50997f254410b828104c209741288287077632fa4a8c47512a132fe10b910305120a341478451006a354462a8cd905ca185c11387e70f461eec3db9101193a361c0928d3900f2386c1168cbea20303944dd4ca78196287a649c2ad0391314e025807d20460e9c1448ca718a64434649471780761c5a3e1c2ed0f852a9e01c8aa6a19f014488048bd823222f2266c117219d11de23b84cc8c4310ac3104e1b847e386a892c41f20012a3e01c8a8e84df0bbc13741238a1e048a005c76f237500260058008a22b0cb489642a9807a0aa2753c23b1d4d43be17e90ee94af00e452b430f85160c3a87ac41f200543ce1ce913e8b8f00f42e3507585de41d2874c03f22b5439e1ca919492b71a544ad4f7d889e3df2872c2ef21e9434e1ca90f28b9711542e54a07889e281c1f050b586d6460a821c36d208542961809124a11f1abc87349578d4a255a843c43d0c7d4146146828f208b185c112503588c645f250bca1703913f6e30b8fda9fef01442038a0a9fe31edc30b91609c37118c10b803f1c3617047c681cb033e068421e8421003a3f9e303860d220217ba7edc28d051e08c41124f8788ba085c20f806f22ae0a04143848b087a0e6c89f87910c7d3dbe09c903a9e5b1634245492f88e224ba795c46f080e121a138c39b04e13ac63988a4e9d470844037455f8a12157a742c46f080e455a532c22d14c9361e24d8d869c8700d409887ed206a2a3a705c1211c1501c6076807093ef00f44fb474587aa1d12705c291051a390a6e7cf6f0ca936b601f91a8944f166c5134d8785220a2c01881310149289e2fa8a269a1b010c8ae4a97851e0a2c01981b49527126c7be4a8f85220a2c24d80a4922f04e448b4a8b882643a2543c28f051600cc0d84a6f88b6163488d4a6188c61cc4527816514bb146c5434a4f8a4204ec2a74a45824e3a12507c45b2229282e01f8ff693d300f402589f6939f0e9c13549c3807e3fc24cec64f00d926660208419200125e623783f892cf10ec03e47d58faa1f9a4a8c41b22ad24be22e8488925302ac01648fd80ae343a46cc5090a71233602b8d0c91870f5c497480b8222282a3ffc11120a11ebe1e8850908d2201237cc46f090d040e08186f88e2f3f6c1f0465d8a12430a32bc41308b23fb22edc04b1226331421343a186ca0e822c5c65d087a195a137d07504de443a241c08b020910fe1ea805b14c10b7e371870e80331a5c00c418b8252273a0bfc6b5016e42f20a2c1d90c92176a061c69100470be436540198c561b8c19f870c802301d4008875900322a4c011832d206227a4061897906620cdc19e8a0f138623f43c781452306439454788a5148a230c44282fb2269030e011832d00322a4c00887590186283c3c78a8f028a2294442816b12a2462488789c282d70be4367414580ea00645498023065a40c40bf89e8818701d400c8a9300460cb481889e906660cbc47e89c321ca230c061819114dd030e03a80191526008c196903113d20ccc8d988fc8047006454980110eb2062c507814500462a5c852878313d22a3c06182f5103e221436740238022006454981450e2e062c507807502d627a41b3832b11fa0e8c011416b8316283c1c78011028a1d6403a807301861b9440d83ed113e43cc8ca87430aa6191421f8999029e24a41d382df02d510fe37280110eb2062c507838f028a030c40d889f0e86192c54543198c8a1d0a0a2c18b141e051440d889f103e221403a8019152640c44f4838b00221d6485a858f14de0c6454b8783151e0bd4367434989660ada18cc0110eb246542a9855b149e24a20c5c0191526004403987910f0e29bc54b818b23322334494855b1b91062e008801915260ef41b8872706da2362061c019152600443ac883d0186270c5378379031623f20a2c07500322a4c81889e900221d641c583b301860bd41798a8f028a230a0bfc019152600443ac87910f0e46645378a9712520e548c8401980221d6400c817f141e1e24547868f06920c640b3c16711310d2637e8019002205fc507878b214a27a4196833b0682270c8cb88fc86330064008817f141e1e24547868f15161e2c53790a513d21b8c3ac80750e1e1c34294852f0c5223f44bc836f028505fe0618a6f02fe0644461417f818629bc00c807500e605fc843892882ef22143654145886e10fc27d84830925006600c86fd00221e6c00c8a0f018700442c48a4f2369006606180191331030e37e839b0b16112421b8639018609dc4b340c38892)))) (q (q (q (ReplayFast.packedGroup 6 0x38d401e85e599e63c12282c18500ae3d4c2288035024a01e43db87b10f6623847f588270bca3adc2d490151efa295c1ff84991e9a1d147a7880b1cf23d4447e8f550c222394319865f0dfa3d5c36c858f0f3e1ca4556891d0a09179601a8451024a01e43d88feb0f6e21c47a888cd1e9e202c73c88cd1e9e23f47aa846d0c2211ec02b840907f2221c2f285d919ee33cc01f8211197a267486784e102b2225412883a90736194432f879d1ead06167a48f53030a460e11a8efa830b475c0258cf719e6114401a83cf23aa3adc2d480790f6e1ec43d988e10f46209c80a8f7d1ea20ffc24c89f71c6a295c7a691831eaa18448cb86330c5e141c37e865f1eae1b642c7879f0f2a14142a3839f01d210bc32786e7030a408a8c1c4812306408a8ebc10f024a044c0958e351cf240ec7a651d5a22e3d428c4c0ed197902260449188a3a70e641af8822a3a304c438088eca39f012c4e151cd806a168c72d81252181472e1ec81a10059472614980be9a8316a476e46159a86350432745138c2a144c40251c78a4204328e2c6ab0ba93a8673381191d41470e17e82e4a383168c30651bf834217ba553c50f154d273e02b847b07f63dc40f489cea377012c03d51b58ca61812889c11d22262ad208ec50f0936047429a51b38d8a1b042b7488788f6221a8d5c787148d46a621d842f02fe423c2a3502782fe0adc357854a8a071afc281444f889e0f848138632a347022401651998c22197276bc0271dad465e308846b100946561cf875486531bdc1944115822a464618a82bca313022c0b251878f462a72318c6110c61460e1288a071df543268648a06a13b03ac84e518186ea07328bec34704dd023e047802ca2c3385c365515d85260a5c0e6515b89ee13c42a3512d85260a5c33b86890b9a0732895c03d01ca022405e5129841a07fc172504d88424132891c1370215445e108803f208d4436108803f0096411a861c0cb05c942761558ed6933b10844ce5089855a171a843c8990e1d281e309822f15391e663088a068ad315a43cc5001807e08348004aad955a22541ce83ab0f312ab61d4839b0f310ff623d83fc8223044455650778dea15c2810c0070149337e7708edb1cd6408470f45e388fe012c66f4205840a178c30547298276163c3944a778f5e14242bd8127093629da828c5210a9d40863088ff0a0030aac0e34ff18a2a39c44054807822a201a7eec80d0f493f6e093849b1c7d3f662908108993b149464e49cf90f6273c7b84f7f873a0f02784c52121393b96039804b007e23c2765c43b085e153c274854c9d5f0494089812b1c293aae0e290889d1f072485982869c87004c7ec4e0b9e2a38a45228f129b0f081c15581c89aa308c411b8eaa9a7f051c64e814299f3114401a812119f2345e80d807882bf014c0af4d119db2291476d4cff998208b466d4cf98a1e048429c4cd99db23eec6308f1299a710cc222863e999b015450f43fd8d861b1402b83fc997f01e445c83de9967114401a811f062a3fc403c47ed99663b2c1188eae8f8f1fb43e38ab4996708dc1168f08995f3b9424d8e2298d30904398863a81cf1fb445c85ca81b7022407380da92071b0c1fe48779ee2098443d847b2206012c10b821310ee018c1fd83f91206035c7f148778426085c7b8826104ba21ec23d83d52206012c03988f110ee302c1fe86c30ba232fa632c241206931860cc907698bb118c7ee4c53825638fa54bc4630c7211142a34a87885e421a3d0cf171f923a5c30b90c68e1739cc4058f148cd73b741168f168cd3387c1168e2886ab142430b90c2854f081c1534351a16203bc16042c381da26ec10982c188fe012c7bf42bd8a2a053c07c4291809600f4800428f85320a54085428981a2032c76b422780fa055450f40498092089c632824118d204a40248c6518de1174113823f18ba31841208c6904520a34147828b08a200d403c8a970f6e168c3d18817044a0d543078e8e843f1f6c3f7825a80930a24113822905220a341478451006a0f3c024821f057a01e210fc7b70f621e8c3d09117043d0af609482c30512254468b40498586012429482270452187c1608cd3196619ac334828d0516114401a812900f21edc3ec8817057a0d541a887dd0762214c38542c38512089c1208cfe85130a24113822919e2124c66c8451006a04a488180791aa21edc3d19050858308fc6664289844e09046784049950e0b0c23a822704520a44146828f08a200d41e78d3f22ae0ffc16082891c8601e43db87b10f463fac3d08e0b00921234128821f18a50b06113822908a200d468882c1025244a2543c2c3044e08a4146828f08a200d41208cf9199a04ac03c84270f6e09443d1821e8587089c1148291051e114401a83cf19e2090414480790f621e8402488a1195d0af615e82c303f22a1a6a2c47f19bf056c03e42c1902e1e8c114866b05860b04334828d051e0a2c30f8d110252337c1aa83511fb6087c1d8825b0e16214c3f84227844e31941138d3f99e233fe4a88cfe9a73022c09b8043055a030254bc451006a08dc8958a969a67005c01581c6854f0a9c0e44c9d81160432644c6b320ad31fe33886810ba53036252854e98171b1406b82e498130dfc07e8386902b1b0c8104289825204ac6884227844e31bc1448c8918fe117410b8f87083e0a041438487076a) (ReplayFast.packedGroup 6 0x168c210860d0db61b5415b9003039929fe01a845100f21ec47f587b70f4628d453f8f2893770b9412f82850f330e7c32d45eb842e113e210916480e30a9c22880350bd61e6403890150b5220b43dc8079024a044c094844f1c4d01c615385eb0f321084038861f137611d4243824d08b6051c7108af093770a9c2f58799084201c4881821708a200d438b84931dc2387c03c88ed0f663b8c41386d923820f823ccc9e900e317ac1538451006a01c43cc9015105a1ee403c87e5824a04a46b447998bd61e64038c2a70bd601c42288035083e124c09480790f66209c80a8d908f333644779887e8e2f04a4249425f84be47b2328c299239117ae75382a78c3e114401a8ca70bd61c5c3cc90ad0412194415383e1105a1ee403c8125083a396a153c61f0f3208f42f58717194e0824328803f196a42c485685a3054e072420e804b1a96396c27880e909ee287c073842f08763cbc7db47998e2e17ac6538451006a1e64213825115860f84415882d0f461ee403c81250fca00bc5038e2c8fcb329c561803508a217ac38b83e1105a1ee403c818710561e8c3cc842704c20974128861f07b60f2c0258073007a1f9413a8277220226ec50880eb11e20b940178a0719c11f9638b85eb22061e64213803d194e2b0c01a845107c220b43dc8079030e0604130825108ea244c30f83db0796012c039897b157e2f0c47880cb077a12ec5f787e50cbe3582561c71723b91e6601a8451194e17ac38b861f07b60f2c1968d4107c220b43dc8079021e04940898181030e1e646be900f04f6307c0328ac28f33350430f83db0796440c5e88abf00ca403c3cc47178bd632dc2f58ca7065a114401a8cdf07c220b43dc8079024a044c09587171afa11d420f848708b638842278e2a9afb387c2278e288f33387c72f90170f320a1c1de8f1c99bf085c2d18d7d0b521c5c81782170bd6012c8818ca708a200d41e78cc11986387c07381251db201e43d9882707be1264210806f00d603bc0748013143e0b04233842f0876337c09d810b06ca293a817c5a90b46085c6be8451194e17ac4f482170096440c1e78cc11986387c07381251db210840378af101de03a409d8a1f0582119c66f4d7d883e1834626c48b124b13e4037471793d217ae30f8ca70e2e08242f58651047a114401a8de9124a0f8441687b900f204946ba4925807e168c4c389248ca308f4228803507b640bc649810f0ca117ae38b823d194e114401a85eb23e635f42d18c4c8bd71c5c11e8209194e343487a85eb1b4140ee09280789afb1c5c11e8209007e072c21090028e2f329c19687171afa187c228803507b616ec1f0882d0f7201e409281131ac6113c6b25011883a121a6d1c137117d35f604a861f07b61c5c653832d08a200d42dd83e1105a1ee403c810f022604ac017844f1afa40ec6d1444f87c220ac3d187d9089d1c5e38b8ca708a200d420f848b24023bcc80a882d0f7201e4092812b0b1a35c2779cd6301ce47e2227d0c90c2606640d9844f2022028434d82eb21761b8c1c88ef3121d480638b91ff883e01c28fec3b5142547ee36186bf0c151c5e6538451006a47ec653832d08a200d404a8d911b4216a486486130332113c38b901103aa1a6c17590bb21b607e2626cc4d07c147ee6c89015189b35bc4168125189942462108f049d5b0ef41434ca7a122329c856841d046a3c5c6539091196f10848564cb585260a5c0e34ca7a12208d411c8229196e32d48d68ead08ea244c025841f042e0a1c03783bb194d47e62c68d92a3ef10748b25091846a08a48f7909123e6369a8fac41d141547ce104803f083e43d489282872296122c03781c7009e01341da829305ca13e4361860aa3e3107489e51ef846a36828f6c26305c93cbe228889506f215222f5c23d1e5e094401a84510bd509f61dd827ca1b3106c8a846f988b64182202c4050df11d1648b8f0921b21d12710c12b024a38828e1c293238540be02182ad1926343401381a1205e03028f5c23d1a1917ae6868c93032e168c2f58f68a37b13dc2a54f2f847a0a02794c3150142001c07a427f877a09fa77ac7031de30ec41ab47d58b52281c3ea81b28fcb00d422891e307c220ac3d18ef10fca08e48de4ef19dea281c79747e59de21f9479451e986aa04d488847e5a02a1f9463051e7883a42b2793ceef140e3c9a318c7030c6147960eb914585f245128f1c5a91de122e622885cb1172295a8d4c01d039a261c11e91a9204d14ce2368532a3c31c043184867847a09fa414c8290f7a029a32ec5d50c1114ce380861108a20f3c2bc85090cba14cc43383dd0c59477e30f8f848c5b184432f862ca3bb16a401751db847200ba76bc2ad1dad476601380150181475e21d8433090d3b5e76b8d0c91db197c3088703025e23b2318c65f0c6146c68d88d6901ce371a8d8c12f026a35c23ccc65f0f31324e11e8c928f3b1afc360879ca19f35d40738df2a12308e48d850298b4618ca80fcaad0d561832782c6d90c192ab6306860b0b36175251ac315023e407c88849b7887210c4244499d896228d247ec05707f1236609588cd8e0226da44ac0350a8e153424c810f197d221e290813b0a9921c601e85da8e8b04e4828472988b6160c848465180f2168c81445e58232431c88845058af623620c2c1851ea6141411c8eb7007e1792282c1850a0a)) (q (ReplayFast.packedGroup 6 0x354c2ef836f0501177e1de83b50eaa042c1ad835f0a9a33042ef8207a35a081a2efc451006a01e45808af515fe1ed43af90190bbd354e2ca84ed0276293c1af810a99b7085c1424cc1824a04ac72b45df9f8a39847ed8fbc832b0ffc10b806f215a0f6c0ca85df07fa11ec43d8f7111fa09741d3821709ce193c4e5c677155918d633c90728bbf06541ff90ad0bbe085c12682808bbf0ffc856821700de0654881825d04c209348fd89d7050e11de36c913e832b0ffc025821700d6005c03790ad220601cc8fd819508f621ec7b888fd07f60e9c065825d0bbe11dc07784e709b6138432781650c1a272c2318521089618d42a349cb939633fc1288451006a01e43db87a31aa6336c6308cc0939704a409589ca832b0ffc10b806f08a200d4025819508c63a7c811807b05020a1421d839d227e1c94865858f212212642a685a307c6043c41687b921bd3a7e231821723f601bc148910304ba09844eb864f0db213e42798689227e28ac14386070c6e152c2a38521027d065610b83ff23f601bc881819504520a1c140839b227e097436c89d68fa73544249419587fe0a440a3804b042e01ac009806f01ba114401a910301de03a4747902300f60a04142843b08fe05241ce83af227e059484886d9021618dc37a87950aee1c5c03c87b50fa60652747c3ff23f6097413082e50d1228ac30385a31a7734ec45c8c9e9ceb3f5c7e98fcf06aa3c92737cd191dd903e609581291b8d03d607a80f9000e38ae21582249c533ee40738e5c9c4f38940738ee69c430ec41a94e1ba13e042a4bcc375017d249671780e71e41081e76f822d1e3107f610381fd05c90a9e094812b1f0109ce4bc8925054e09cc6ba8df31bd229146fd892f8b0e24ba643c71709263b7466f8fca92f30a9c3948de8880f01442038978924b0a9c0388e02854f09cc2288035054e085c492845d083e10148ab8fef091601bc6438229048236242d183e1105a1ee403c858d2361362627c860c990f0a0473d85b309f228ac3054baf8c9e01ba5c8cb91035a2eba561c23f15e124961538273124a2b0c643822915e2364411b8492990f2b0c1208af1144524961538273006a114449285a307c220b43dc8e1b1ade288c81d49259c36085c228803518d2321c6b7812500f21edc3d98817104e0f7c24c84210c1a1b644928c69024a321c54b86fd092636446f78cdf853e3bc2643ccdf046208dc6c44af184161704747914e854f09cc0388d771bd6107c24582a701ce16346fa42a780e237ac20f821700de321c642822905020a1c183839b1426282c1534729883a3cb22c8c6a30e6d09ce578827308a200d41e785eb0b2237cc6ce845d0e52372c6d3841d1fde44f470291e91bf51ca65788d9d04e617ac2c88df308a200d4120812b00f21ecc41383e10b4639ec62a459184e62bc42f58c831902114401a83db1b3a16446e5812900f21edc3d887b3102e3fac41383e107be168c24c87288b23118c120813d0e6231a46328d1b19a618742c885b89b3b17ac6f44917833232ca394cda718d2245c6e58d8502520c548c88dfb0e521bf439283530762381a6ccc41b08e2161c8704d8d88a200d468bc1351a2e1c1448d491788c63c2448b83a31b19365e0a78d809b1b31a419288230c3a18e26bec2412299357e12f86589a8311142a74af180e217ac7014a7f84a22a72139ca7f04e608c46d34a7f94fe09cc118832d04523e1c6d04a7f84e60cb47c28273046e0cb4114807114fe00f410b841f224a0a0414391fb00de013c026839b060e2bc46648a12996f1c1429e4a7f80e237aa139c2731b9629fc6a0827304523e1a139ca7f045200f46a08cb704120ab465a8d0d22960a0414390e9003a0ed41398066996f29fc8ff8cb684e709cc80680e50c3226ee77489ba9a8329fc03891ff1c05346e3988c6918ca334c30d90370ba534661168f2499cb044c74f4cdf9b1a08b46ce4cb79b2e08b46d34caf99ca08b46654ca799ba08b46614c1f9e4208b47734bef9cea08b47374abf8bb207b253fcde90926085c0388deb14fe288e5118d9094ff170464946418e62118c3204a23845a3682318ced9045a3c4a2c8c4ad0a9d0a9e6cc822d1b5101c655f8a2308ea440c53f807108a200d45f782a7025201e43db87b311c2209c1f083df202a479c7778caf0c6216448f142a7957e288c213825100e20a9c78390c923ce3b1a5f7cabf1446109c128847514fe01c41538451006a2fbc09480790f66209c1f08d5f23b92fbe68d8d191e0e42bc8648ec6957f00d42288a7f054e01c45118abf17de372c09480790f66209c1f085a3041200fc867845b083a1634505806f090a03bc8d44bef94462afc5e8c20923ed2afe53f8071054e114401a8dcb025201e43d9882723ba0f8253fc071054e477a511c071054e114401a8abf17a201cc881804b092604a403c87b30f76209c1f08d411a8e352c01f8209215a42c478b900f01ba29fc8e68e972396102c07785e91446193c4ff90c497a301c46f44bc3807a01ac834806e957f0a9c11d849280e30a9c2288035042e01c401f85eb157e3fdc20f848b224a01bc85691fb009e0134578822909f218344eb85a31fda0f8422d882d0f7246c403c4af1996a0a04143839b205644fa561cd6f01ce379255fc071007e085c01a8451054e17ac38b8493047601e43d9882707c2) (ReplayFast.packedGroup 6 0x242c43e427d88a20f3c4b6870b04fa1f3478b8fc91d2e185c28a842c87e71cc4231879a87e339cc1168e6a86a31f4c126c24d007e082411f900f196a2bc41f88d4b06a10fc61268209047e00fc65a8063201e42c4130825d000a065432780ef0cde0fc4254861487e3114401a82b707e20722126c06304a2065422880350096440c1f987a108fe01f40a4815b09ae093441280790f6e1ec43d18feb19b23c5c7e48e970c2e3a4c7364825822604ac74a47a581da00f428d85810966242c328887c8f430fcc031826104a20014228803507b60f3c88184d71aa603b480782790eae19742ca882d0f6e1ec43d18cd91e2e3f2463083551db51976120865c8f37293c274829c89af0fcc0318251032a114401a91030926354c094803d01da403c03c821304ea1ecc2af882707be3c5c24c8a35017e022c74b4207809611fc03e815f040e440c03984630a3612a42c08a6100ce135c00b856b089618743a847578e4e35f463f87570f3613d43cb465d827a346a320c4391cf62a1c35585d30cf616748d182e48abf32247fc863a89531cc4231804b01d213c48ad8a6112cd093622884630a361cc42c08894840f09047564063849a018c32e8209040d018e126804b00f6408c23f8005032a1974104806300ca19046a884a9092513062d1895707c213fc41284c1106a157a385cf15045a3b6a32ec65d049918566508615148a34f2320c229087a114401a8d510cd2124c26186410e62168c76583e1027620947f5827d8e1608b4735880b1db509360259023087206540388451006a0f3c039827d216200fc10480dd0f42403c72e812500f21ecc3dd882707c2168c860802d033e353c12647a184fa082411f828084fb065403887a5042e3f1c00287a5042e019410082130096408c13e803d08fe01ec88184a90f4120b603c8189030e060456044a9848210ec2548283150e022c1af91228f43114401a83cf092604a43d044a984820a0c73d8a87073a0dcc254816501a202ea3d2d00f04fb012c811847f00f6440c13e82130402085c416427d8096408c21e842f000a065400a83f30f4a396c13e8451006a1c5c03c87b70f66205c41383e10b460a1431c83bf0dfa321a3d2c281000a0fcc88181950096408c23f8015087a10ec217807b08a200d4120871700f21edc3d98817104e0f841ef85a31cb6126407387a505b2124c1428639075e0f1437e835721960a7c76c427d848209f21f9c4210009005603884211f8d001600a8005215a012c88187f71cad0056025902308fe10f485681950fee0fcc00a8d510cd2124c63284c2802b001488180150402084c02587f7204611fc03d882d9cb61e962288035079e04943d0c0790f62352c6a38fbf13fe1e8200ac0150cbb08a414044c39a2208b4705429d8e62221a00ac04b0fee001472d83f3009601ac00a806f01de03743fb807b204611fc2338f71000a42b40ca9103024a012401a845100f23f2478b86170f620f3c6a48edd1a96351c7d88d3b1f7e095412987a1053a2afc4ff43f3800a06540388fc6852338bc1168e24800b085c0378291215a065422880352206001412e826123f6193c34483f30b460f8441687b919fe01e40928c9e87e7183430384e7228228aa002c21700de06542288035009601ec0028281050a08a412090f321220fc62d183e1105a1ee438b8078800b42b4103819500e20a4472e83db215a085c32e819500e2012c811847f08ce01ec7b8806f01d20374801829108a200d41e78fb3049a001476f424d8096408c23f8d4d00f603bc88189ff1f9a3c647e08e990c2e1792002c03508a2049403c87b3104e0f843dd87b1105e0b640f681650bb20fcc002809f053606b45c88ad9049a04ec714429d88a200d41e780790f621ecc4178513100a1eec41383f107e614441f083df0986001434e85a7013e215c14e87a48fab0494472419587b60ffc0ca88fd084e098412e825108ea455c856804b220629bc3fb83ff006a2a4c4e58e67194a328c7168e230faa193c0f7806e9527476c73749cb824a114401a80790f6e1ecc3d18827005e272c7938fd69397318478f8a931e4923f6213825d08ea455c8569103042e01bc32e848b09f2275c27088fc832b06541ff90ad0096440c3fb89cb1caf09446a9c03508a234ee72d8edd1f9219ac78b812500f2336e7fa8c60939706547b88d4b1a8e012c811847f087601ec1ff87f7215a114401a83cf2206396c76e8fc91f623efc09289cb092619ac78b80790c2e06643db87b10f5e1e8c3d08fb7044a056409d831322da44224e5c195024a012c811847f1f7e0ffc8568edd1a96351c03d8451006a08dc14f80790f6e1ec43d987d91fd61eec4058e9702b2055443e806f01ba029c04f83dd000e06d238ecfc71cb63b7478b812522f63fd450345df8e3a45c21aec10d020e0d741b18286832b06541ff821700de0a4485683db009603bc07485df07fa11ec43d8f7111fa287c1d384e709b6272c530860d0b4633fc69d45df87fe085c03780e901de065414890ad2206177c12091fb0502097413089d70c9e13e42798cff1d1e118c3988cd30a8d177e1ff821700de42b41ed91030bbe0974130865d0c9e19dc3448a2b0baa181a32ec6bf0d8619bc33d865c8bbf0ffc10b806f01d20654025806b00260a448569103204601ec217843b08fe336c1da83bd02ca))) (q (q (ReplayFast.packedGroup 6 0x39c415e471d8602409a385c15b0105132621e8581099223721a8c3510f6519a620a8f048ca3170c43c46418b1e1c942318a9721a218e214ec463053918b63988a5c8a0b221432143df829e202c28a83de884b022c89143fd8e0638820cac45323c10446380862c81ef0be40f9400d86aa21242824005801a42b420b800d215a001402591f508423e62044c03120750036088800d2206001469880891aa9003608881950112330c02083d30cf60b840258073006600346a1847f1a8a25d403e8cb1034a33741288149022600b41168c61010a1fa43d187cd0f6e03dc2118078801b04441fe8195011234d40068455084902260258999022219ec337847508262a2c8ab85ce801b154c23583d1032a010402583d3022219ec17082dd00e6330c01981a519ba00b430b8199045a02143208ca10112022c006851519611906116803307a2049403c87b106aa10964d08d3c87e3105c5254195822200146908111000a0fc46944111800a012c8818073032a044432e8d2e8223012c32085e50c6206548818ee1032a440c3288e5f0096440c3348423084a3f0c23f8d4512ea01f474d8f1b04a2052411681108cd30494019804b22063f0c23f8d4512ea01f474d8f1b04a20524116807910be1edc21591868ca306548818e5f0c820654881865108aa26847dd4651a20619441168f1a8ca3440c0928033008201e43d887b51fd640644058e9b082e26844998fbb085e29ca320c195000a440c3208e532206001401e82611f3919068818005032a3b543209103000a194422a83f31f4919460929103000a109c788822d04a211d401b80790f6e1e8c5038c551f59190688180051f3a06560ca800500e6012c32e8641007a194468f465d87a6010447846418c82001468f4641800a32643208cba8ca344946934641800a109c66a8251045a31843d187b70b960fcc69145c78a1e114c4034195832a012c2e38631882e1fda30ac03322cd171e0ca82a7032a00144f48f988583185c0cc8a6484c310742ed41958582179423a8261032a001420e91571f510b0616081951db90b06160822d032a3c5a160c1951dba0b040ca8615032a012c318902308fe3efc03d81491cb6010444b85c71d2d18c6019910304a234ec30ac45513423eda160c005032a3e62130c2610bca46b416045e58082104c2ed42c1832a0b0401745c782b2105c884455f8c9e01a2160c19504c2171c10982c110ee0804308861f00963ec472d8fbf0066115c1e885e51d2e27fc03d82510abd171e020804b082e01aa2afc0330e3909860028261098708e411a8ea884c300140ca8261042608047cc8913029227fc1f984c284c300140ca8f99084e097413084d7883a2eba261ce4f1f423a4422b91ae84fb25a40d6897a832b012c4cc83f1032a184400284d7042e115c7668e4b024a08e403c87b70f621e8c7f5827d085e10ec23d847f1f123e5c3d7880b1f2a3a2c210806b00de004c06e84c3092604ec08583131e16066482244c39d9a08e422b80790f661eec30f88ed053e3e7c05386d90b1e126480f854684fb00144ba8a7f1e1506560258999000a0fc47cd84c3042e0654025899907e2001426b84551d9a392c7858f95045a0664092842100de0374077864f01d2097450f807b05020a1421d824121e6432c249909109320a7c2d1827c8987085c0ca804b13320fc4002842100de193c12e807b05020a14114824121e642442d184d71d9a392c78584c3092513fe1208a8e89af00cc0188e1c89870664260c12f053e467403c44bb84663ca20afc47f02bd12a61ec8431088618fc2e2863c885b00fc65a43df8f9221542b04351904e0f8a13ec1b5014e1ef43eb41118222276c54e4207a2de01ba0cac04b04c201ec1ce828481ab18fc31d861b0ba5018e08c8e86800b001402591f50982018c002842704c211d40ca807101aa057c13e8207195e12ea13ec19500e210b42609103000a109c12883db07e2035475d83df08ea057c031826108a200d403c87b70f46357413e84a881ab065403880050982018c06a8207195e0a9e20e887081ab0014489842704c2018c0449103032a01c41ed83f1098200f4216847508a200d406a8155054e0d4403c44a9999612ea153c04b021e0a9c09582a91aae356450f40d582ca107406a43df82563392148c46b128d018e21683db000a0fc42138251032a01c422880350096440c26091f5052224940318e2718c21f9c41383df13063f3a148c91302920a4460f8a450f8e2fbc75d84a88983001423a8c5489533bac1168f22885b00141f9c41d14dd0fc620f88fc86a30f3c73a87b080c739a40738fd0802b383c08f81351c2900160318005032a0052161d101143509f67928c611fad093608981251c31081e671822d1991018e031826104ba09341148207216200fc104900f196a2bc46a5864e840f0934114806304c20974002819507b6012c88180730842102c103803d01da403c109827904fa1f4c67f864100fa05246058351194e0b0a1a8c631025608a4228803507b625b438587570af639042ca849909fe1304445863a84fb084c076803d009601cc23184b30cba1d14328855f0c82171c03e87a502c9081e12681950096081c3348631098611fc03e814902b61f1c1f8420786a200142058421049a018c130910319fe19a41f9827d08fe057c28d8581040e) (ReplayFast.packedGroup 6 0x3332671c63f19a643720b0c39d02c133762b7855915392d0e3598b1f860222fa421c9d307ca23a421784331085125e24b86fb0d152b26360839f238529a61cd86c303d2470a0b0c2a702c1285e1ce8483031522fe07682b68e7b02c40a346f780be077a31ac147238e04fa23bc12f002910fe15b867501250d3e076916e854f386c08241fd96ae2c7c19f8af682070794081410186020e640808cdd20ad07b6298852f1485040e0f581de82030e641808293064a19e45098a1714d20c041cc83250c6a0f0445f82a71fe6040433882b7016a10fc0e982930cf207f437b86810dea208c081873d02fe077c0f684310a9e0c041e08439052607f489f8759034e05fc32d85e908ee2b241a78a5512c22acc3498acb81ee385c364434f95960d3c4844acb8d1e1b244408889113e1f8407b894112b222d44b1434f94a22adc4c28aa9134a14c4325834f1f052b263ca829303fa070c27b860c942f0c041cc83250c6a19c415b8293078219e40fe86f70d021bd441188bf054e44fc39e8a6904ee079c12e8a1703be05a41e984310c7e17342c4897e917f337441c42a786020e641928ff30ce20a9c15b455b825604a468a42a7917e10ec2208433054d15665648559168615745a845598ab615645a44ac995962b242ab8ad0936b1bbc4da4cdd8ce20c9266cc0c705f2425a099c7090266126c59f4cc995ea2bfc2958af28e7b067c39e49299d5632220efc0b51251076e0ef81da94df214c406868f0dc61c34117831a8fe30e4410e8259063620343f845e5892633242f28f3514de36ba665c4531b8917966d78cc90256124c23a8ceb19d217942ed88711e6200fc7188eb3093608648ab8af0999310742494cc38dce3b421f0c45107c132d6240804b00fe01a40358897019a45da659c1bd17cd076e0ed802c8e9f1a4436546f18de21d3a227c211089d08662d4821899630f3c2268354995f01cc2409012994f10d486a40d191aa0eac0b181690de603440854ca58a860dcc39c4ca38b523e8264fc41d22a1321e74883151e1916762ce81a498bb19c434085d496fb2e2c5be864b1719314e1d88af08013378c004846b1c0900266f98dcb1b4e36140048e02985730ac3654bef8bee05ca5d7c64710f52a9e43d8a778c8a28aa507c64b1856443a489c6e5114f192c43dc7430cc621e643a88a68f8f06b401742a79fe60c940458527175d015e7ab8dc100ae38ec6848d0b054d135e32d865503d217b202bc0571e8e34246858dc10bca3d5a1f9c45d0911086611c835080af00e40928c531eba126c10c8f5f00ae390210ccc531eba015c7ab8dc112263aec0a487c71d01015e02b8c531eb9015e02b8f571ebe3d8c6cc8f6704323a0475d8dc0843337044898bef02923b042d48aa680af3d5c02b8f4b1ec608641f98f5c84330494228898314ee21446e087b912a2172c3108f6680af3d5c1ff8d091a1611bc5078f5d130621246e08feb00ae21e4405848d10f6225c74081e913fe135c10c8f62941f283c7ab4c5589622972629cf5707e70fcc6e0464f80de01ac027864e84cf099c4ff486590ca21ca615d1050cc5309e371870d212a243a5f3c2ff1ff10d26181834897c70e740b44b75837a462a51cca39221d2dce5b98be316ea15745f64b7397ce2dcc2ab8b7a97cf15642ad8be6940f286c6138a0718551006020840100a201b2616c44d22251f2688a87c894371cfc50d435188a20d42088c453022112a61e984a8823b113408e4c2988aa314a553c44d154d27be04589ee854b1a841524887872a221a14bc03f052d302e32e85e497df107c8e740db809a036a005c2f90015295e2268a56975f01d48454b91a2ba45525a6c01321812bc66e680051e712b06378844a91f301042e1821107d207240bf88f8957f13842ba4aa387a2465a3e4d0491e7116ce2d987c8891311cc2444807949601042d183e50c661264403443d887a18e24e5c4f913ad011602289ca953b37240028f36952f01047644a9380262a8a547c70119f129ce09a861494cb46040e54689945607a434482e494c3004c00d806a949f16a445c4a45940e309c50fca07143d286e5228c27140e286a522c7630ed61d746164a1f8eee3142503c77d0ece281a50dc7630eb630a2503c773189d276e3b1876b178d0d4601a835100f1272e20784b713a5260e2268fda92eb34fc87f44ab895643e225ac075096925b60f2859f0bd9259e0028272928f44fc1e3839b050124ce3b9917c83ef0a8486d81f6854b0bb404d82a4924b3cc411b8eb491fb2a1c32d48ed96ca2d843b28b4c91bb08dc1168ef6819b032c066807c912f408c1d3807c912b04ac0928e62910f1b9418d408f807e072c17f91291426023a43cc05708f60fea43bc23f041617040e4485788121784305447d8c32118c23e4297852e0a4c2e08f3290ab00140c2465d80e61972417c24306fd20b6030805d0059209631b85d4900f10ac29d45c786760282147c2d305ae0a5414c8105213e0a3a216c23f041210b2004c0090b8d099613284810c32196232ec04b0cb91fa609d8521051d048e01a8451046201e465987b1000e3fac09147e7846247a23ebc45508a23e523e9c23d0e62453a3e4c5bd18b91ef6105823f0b82453c0e4860d0e564632311c5a30c46151a3d2c6b30d151e862de91268f3710ec2a747578416170c78247458a2a)) (q (ReplayFast.packedGroup 6 0x10c421b81b7807e01740db41a5855a06940ef431d825641aa16fc2b505710ade0a78c2c856b00fc0fec98700d507c61088987138505fe55f859482e300241b683690c75011e5ab8b390a562d2a004c3010012011c16c83c082a30e4c18e410186820b7a008c8ff002200b2023c2b7008d019632590fa80c72cdc3b88b3c808f0024564804700c61e541e3406386021aa445f4047860207f47bb804703e210fc032839d0712018c5648009020205fc1e387590f2611140a88b07158e2c5c5898b0d0d3a0ad456a80231102227c35c855d09c22c220a8c30102fe0e247bb844502a22d6459c8b5316aa22d4219817082a30c041c48f77088a1a5c2418b6116422b345b28151056a2b820a8c28d0d6e075417c80231102227c40081510d71120e18083891eee11142828483164d141634b8389051a120c5b48ad10d6e0ad457381d505f2008c4408801018e13845a44445964a2dac58a8b5716c62d9c372864b0e86141445241fd808e07c421f80631592002408081fd0b46179422283c70c761d642938b2515fe2d8c10e86271e01149e3e48b0115f6120e32588b50c4a21e433041fd8012179402381f1087e04045a181fc888b2c0c58a833f15d110ce349869916cd0fe617c9134856f03b4859413396ce2b3c5728b4719b22cfa048c1851b75011e032839d001204040bf8047086a1114084908f078e41f439e404780ca0e740318009020205fc023842f0866042408688390162006c1e386b322de020c0a390cb0496390c1088dba808f002402383c70122163c39e4091a11e05fc39e85210a8d011e031810100ca0e74084843b020a006c041830109060adc35986a90ce605fc048852705ba0a4c8b780470a4242cc56480090cb618e41e3879509ee13842c983f90bde180c7a98f3d1aea372c0998df2887f002421f44e5885e1e6a21fc1290bc90d3e1a7852d0a5e30d21a7cc330a62311212ecba10a622e9a0e1c42f086615c2032c30100120f02031c00906020e6c1e0405f84d241b4135400982020c0400480630ab616840e1842f086e10c42198b33087e139427d805f125209740b0856d00ca0e6c13c8a690c0a0d3c56491c30ab2356a1a7c0650386156c21f805f086210dc0f185d080cb0d3c03281c30ab610fc02f8431086e067c2e841b98ce60692032c00900ca2b240e18435085e196c08085a10ab610fc12e81610012139459980630ab210cc2b68431086e0c0402f892909f60a4c14086ed205617440dc859f2086181447645d183be00b401f916e8b3f167c2e884090bdd09760e1805f085e408c0e18431086e0c042ad843f00be24a400484fb04ee0e6c13c8a6904ba181437b405f80be00224a3c2311469244e1ce816483cf0e6c0f391c28def070c219842f001213945998ac90ad616842ad806302ca1bda21fc301015610fa476c8ed1fa91c76595876f0eb62d920e1c0ed03851bde5648a2f19b91bb640a8d5a838705fc180829322de0adc33786750ce2011c004800507fe10840e145a183e2156e080855b015602c4241800502c1156e00483ff02fe0c0415b86b308ef23142108465800a070e4b38dd880c70024087806308ca070c44a446588ca0404784855a88cb018c59741c389ee1c720ddc19f0395018e23280090602018c3598c890bf617040dd82dd0cf21b0459981c30e761e5489f41c3860211940318c890d660adc59980ab163e043c004817f0386017c75541c3886211042a441bb8602119403186b3056e32242da81bb03862c7c087817f052611dc4fd82810736470c0f381df0862230c2a78715128d11de180846500c61acc15b80ab0386043c080830105260a041cd8ce5238511960878009020205fc180829304162f9c8b7905709ee19bc2a58a170405018e004806309f61812031c1c31661005623b80150262018a0e1c10f001204040bf85a108661bb408580ab22de42cc0e1823f083a231427b854b08c91bb60c585a108622c7c087800902fe0c04599854b0e3a3fe40dc86f68b431684376818b0b42043c004817f23791bb6087817f20a2156e004855b084222522adc10f02020c0414980ab142e156c48991c28b43043c08083010d5e3fe4859823f01561684784810b0a4e1cea2d0c10f06023fe40dc8b33047e070c85986af04f62c7c0bf8293165e062c40a8549194e110437689fb0e6a1684081902a966713dc0044b1f82fe0024223843700ea13dc087854903152b660ea91448d9b075407b82f90d261b32517cac923861b148d98ce11ab608c45b949138906042c66681608ae710d46a042b184061832004c009069d014643e8bc280132c7c35986a90ce619bc0808293056215cc5998b35000a082401f8a6114163fec6d6864f02c204140278051045208fc13b839f0bda162c004457382fe15cc0d3810105262ccc59a871d000a082401f864f14c2163c0b08389073e0e6c5178b2f1bb22b644898b5516a62d643b18e06966b082401f864f14c20e7431a4b338416183430581c3166329a41404b2f822604a47444b2d8d7e1b043ca49bf965a26fc5784b2d8e0a1c0c7d14b2b96c62d9c3b18b6a91db23b459587750eba2d42595cb670ef62d3a582cb2b166614ac5964ad9965e2b645828b31166a07543b18ce892270f7459e8b0716762d0458d8763122533a65988ad902d6385c07b4ce58316042c1538ccd8876) (ReplayFast.packedGroup 6 0x125e37186290e1a10cc3478b3c85bf0024196836d06b20dac1b4807b09da1d643c5834f1132224c44d888507da21d416f84770a5e1b8c005831b162629a424b452f80121d64276807b06d60db45b383f9167d125e005862916ba2da4323866088ef2bf40058afe85bf224c44f829306020024196836d06b20dac1b4807b09da1d641db878b069e11dc16f8b0115a60e548768fe30c8e2be223bcae516d63f8c1ca86e50e86191c5af42df9126227c1f68009065a0db41ac836b06d201ec27687590f160d3c23b8ae705be0e548768a690c8e2b7a23bc893113e0a4c1808009065a0db41ac836b06d201ec2768759076e1e2c1a78fe308ee2d745b483950c8e43b223bc899110a0fa634786c8869f2bb45908b25164e2c6c59186290dc210cc0b3870c85bf2b9c16f8ad4863708741c8831a85bf087444340f785f20fe444088890fde1f8443a80f7180229a460b825983ae07e207bc64b03aa0e5c12c8661045e03da15bc00906da0cb41ca86e502a2434c873874301e2154c4898b7d171629a43238b8885631b941f6889f02a2434c87382b117090ad686990e7056303c42a9891284bb1a4c36441ff80120ef42c785931e99011e34c804680f703b403d41fd8736079c87e41b787a60f642188ce30ba901ee00784fb00120c0483884f309f2139c03d4171873e1e241e440b78072295c24d8828811f186447e407b86d60db42a581c523261afc1ac829300d6193c530804b073a0e7c1da81051d5e15bc2ac8db8801f003c852800906d201ec01f820909e207f203dc00906d2003c852807b016e1ad40478171238619f425f8a8b19ed05c60048369001e1ad40f884f1092e36ea03dc03f03fd018e1da805680c3075482a4047820243c43708bc0803304ac0928e4c801f003c00c852f08ee05c4004836906d60d64180829301da2314031801300c200fc03d83bd076a00141538577008e161c3068dfb1bb2361415b8d74808f37bc6f58dd31b02011c6c84063860205c400483690526018c03dc07b03e20f248a881b71ea107c61ce839b237501ee03d81f11b7501ee6d88d8b1b7a359c11c8a4e80c70da414983b50ada0ae4337887d0c9d011e11c8a8e801f14bc23b808f02e200241808293001e02d415683e9008e3cfc6db804b030a11d42468897036e331a023c3b5000a31e4028400f88ee00641a7852f011e00241b4836b06b20c041498063057219bc346800f076a21f400291c314c20a9c0e98eaf15fa4154569400f9e9a011c6db800f0bb5018e2b682b500ba011e7a6859300f50066004836b06d200640238be903122bda023c00906d60da41b6801905be14bc23b8359065a011c5e78bb5179a2f545e986e30d3a1dc40b3870e808f00241b5836906da006416f852f08ee023c1ac8293008e0f7403183b5118a3e8469282b080c7023c4628f3e808f0b7c5ec8bdf176e2f743b886970c862214579889902010066297847702e200241b5835906da0a4c2b8804700ee2c1412e83e900320f7403b804700c618ac3138b6280c734b47a18fa9076a0ac200ccb3f16362cf40318019233e190a12ec00906d60db42b884770a5e05c418082930b3e0ed401f8061036e09722cfc03f1d4915c623b834f811e05c41a781a70472307a1a7c08f02e20d3c047800906d200146c9856d84120ad22aec6e302a24254080452f8d521afc23b800906d20c04149852f11a20edc07682b922520ad2297c4770d5200241b48497860203b40f882b884bb011c12e81ab005d11de24b83ff08ed14b65d58a6917e1125e20e84211ea101ee1e4839d073601ec6db434f9eb608d477e4047869e011a16fccc9092e0b7c5f544978a6214bc5ec425d892e0974297852b15b5125e5d18ba70a5a2b9212ec25d15b90b7e2968bde837311248b4408f81da023a0dbc60d1fc6180a047c009011e13dc0db84f906da0dac2768341092e110416f860d0602018410881db105a06e415c4497811e00241b583590602125c084858f0b02111224bc08f0b02125a2adc2731ba5149e00482ad0206470c1da8ea4892f00241b6808f09da0dac2a781b709ee13e424b82170c191396591821d1625125e047858f122600241b6836b09da1394180849707921416025839b0105125e22d8db4890705bc5b641b780120da404784ed06da0dac2728359060206dc01380ab0b1e160416f84450212024c33a82b91b5a120c1e44445873a2f8c00283c885bf148428e8092836f023c2708301011e06dc16e82df0b1e0f2216fc005190506de004808f036e0e7c180878b07921114149887d06d20c0407684f705bd06de004808f09da0db41b584e5060206dc2c7844507920e74241c39b010236ea222c009055e05c4047836b09da44e42c6836906b200140b08f99005e19ac7e385a915ee05bc5bb41b780120db41b5808f09da15cc1b4835906020a4c21f81b701da0ae20d1c3d90526470c50981a300590d0621b8444836f1a041ec8687007e2e441a081b7088b111c2a7443f93f6125a047c00906d60db42a590a506d200fc04781ff83fe06ea047c00906d60db42a590a5016e0da425284f1011e111c2208521012606dc15a408f80120dac1b6854b016e13c425284af09b62b24852817106d20d64149854d085e10dc218845b0ad610fc0858109004e0e740b48dad011e0614677443f80120da404982b50683))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab41e541e394c2042a0efc341209d076e1e984310c7e17520b3c60b005e04cc11c8d1882a32984082413399a6109418e81018ae640d207bc6e50fe10186005805d00f6003c004836b06b20db4180829300c20e6c1e480f716ce24244838b6102021d745b486c1159207fc83781e704be078c87f875103be1a0c83880931d550406004836d06d601ec5b38b610c520d6459184ed065a125c44d88750cc903de03d800906d6002c276835906da0cb402380f715ca2b5c570876f02ce125a07bc00906da0dac03d84ed008e0c0402e806100160d6419680f7164a2d8c080871d16d6008c297888082030e6c1e484e103fe41bc2a9813281ef0be4004836d06d601ec2768047060201741cd83c914d20da41ac832d052603dc3608ac909c207fc837825f03a6154c3a886df02021dbc59d8b4505462b32080c2f9065a008c44488830fc2214c0f982390e1903de17c80470e3a008c1a7888911061f84429849716ca2d6c1ca81d714de07ca030c00906d6018456a800906d601ec589836d162a1a3c02e905500c70db41b58b1503a6075c5648b0f162e1b0c3ad806323850186005807b00120dac1ac836d065a01845b38b2315c60e4410e8ebd03aa03da030c00906da0dac03d84ed0202011c0304101820200241b6836b06d201745728ae70eb60a0402b410180120db41b5807b09da011c0058359065a2b240e9905515ca2b5c1c8821d1d7a03de40887f304ad011e219868f167d002e03d800906d20dac0058afd15a60be41b68aff00ba2bec3b7847700ae222414087e114d2096457c400b80120da41b6800b17ee002c03d800906d22fd4005800906d20d645dd80470d3214c4005805d00120da41ac832d06021b8c07b810117321d6c15b90f111260fb444f82b4820307fc24140f78d3200241b4832d03b62fe4371875b01ee43c2023c4ed00f600241b48359065a2e4c5ee8bb705f21b8c0a88be10eb604041f48047101d0546276800906b20da45db828d00f62f7435b805d065a0c0456484e103fe074c5eb8b71072605440638fdc820313b4004835906d22edc03d8bdd0d1e040407bc899008f22140b5400b80ba13b403d800906d20d64196830103fa03dc0238b9317ba2edc005868f0ede467c080404786020024196835906d201ec276805d03fa03dc0078699008e2b2427081d303fe0ac43b782b700160be444488830fc242dc42981f30202069c5dc9071012a127a15bcb8f0aba2db2158c0471592074c34c807b001e00241b48359065a0c045ca8bbd17ca0a3437186bd09222de40a8880f10261f7c40c8833113a165c388861f056241c40d381f485631acc04a82ad09460f6c2ea41ff8aca1112023c69900f600241b48359065a011c5de8bfd0eba0e54890864b0c8e14b2023c76f008e2264449888507da227c0058b99171e1b8415a815116d907f6276807b00120da41ac836d172e2fec5ef8bbf05f21a4c0fe8bff0ec60adc44086ca83fb00241b684ed06d22f7c03d8bfb0d26076e564815383a6415207bc53117262f745db800b0ede1b8c44083ed113e05445b8839d07920ad45f0856520de0a0202ec4ed00f600241b483590eb20ef43c581ff02a60b7c02e853107f203dc36181db17262f845ee8bb717b6002c1ca8647234e22020edc36906b20db43148d05022e049c6698ca9084a325a07bc3f903fe054c02e853105be1e2c00483b70eb213b403d836906b20cb48e181d303fa18a408b80f7173a076c60940f785621a3c62080f721a630dc4068a69114622d460142b18dc61c346138899072a2214620800b174907f65c98bdd03b7002c17c90aa834b1f840fc40f7872a191c8698a5b21d9017600483b709da003c1b680f714a629540fe8ba3232602d405581db238619ec02e81a483fb0024196836d09da1d640a980f706b230543c58c430562220403d816b187d03de16f878b00121d6403d836906b20db40fe8bbf183630741fc80f7173d0fe6007831b81da464a0fec2df0f1600241db83bd0eb201ec1b6831b18a21a4c0fe91c30d863124076807b00120db4628800f060241c48c981a71752075c56541fd80f600241b68c51001e074c0fe919320aa2ea20fec2e100120db455c8abb06d22ffc18080b50156040c0fe8c490b16301c324821d1e050c6e16f815303fe1e2c00483b70eb20cb41ca86e5056e220418d8743114620341f4c11721a50c6e03d800906da192c323831b07f230145348c46863700241b4836d06020c6c03b8bf286370a4c5348fe317350ade1f6889f056d0b7e0a981ff0f161d64276807b00120d641b6832d06360b7c44083ed113e0fa42988c4f056e30621f4cc3d18221b9486990e702a203c42a9891317050c6e625853118710b7e00484ed06da0b7c3ac86c885bf1a4c3478c3a82a70024196836b0eb20ef41db836d06b20da403d84ed0f160d3c16f8b6115f62d945b186e302a622041f44153872a1adc14683ed113e0c6c86990e70e862c4407885530c8a244c1358acd03a607740a98ae105f2200216fc009065a0db41ac836b06d201ec27687590f160d3c16f8afd15fe2c0434786e3072a15c4440889f0e8622d43238ae914d22be22b8c6c915f90b7e16f8009065a0db41ac836b06d201ec27687590f160d3c24b8b67167e2dac219852f11021b22297c6e5072a0fb444f831b0e862c543238a6916bd) (ReplayFast.packedGroup 6 0x14b616c85ed1b9d149e10b860a8a3f02fc181918a8a0b174c11f85cc8a0709ec03743db86160f6a27ec6e90d461e0c39a44f1872e229a272c2ef0e9d138604d843a895b1bbc39d44a3a002009c84e420d841a00fc0378ffb0602071a0dcd16103f5033e183839b03720b94067857489430e7428240e38922038c41d84a0820b0e6c08244978d3606a415090db2371123e3138af089070dac55843a390621582082c279079103f607e83a3020911de1bb8cb282c30d8c0b0446f837a457a22dc30504f60f02223c39b06e209dc1e044458c9205144328662887f1a543b28a3888770bb48db4437824a123a219c2fd06d20f0a216c65503d2196a212c46107c90fee4b685ed07b200b21fcc6190ca90fde2bf8cb687eb032c48941b39f46328c767403b807606ca191c04113a50c6e191831a87d31b1428143df85be32ba1edc1dd03710e4e28f854e86cf1b1436183f6869f027485d434181960eac7f1432386462f243ad8bc686471d9c3b08bfa86372ffc5e5877317f90c0e4bc80bc85bf1474223843b0b650ade218843920210ad612c863e845f184c117862e8563005c00f806a854f1c4c38f88c2853313d450042598e361cb446140b1816245ba12bc49b079e14d4424884b100a209c3078e5514ad02361b783c480870234021813d055a12b4060424d912e09aa0ffc45d201107f602d85e707f5079e2108cb4816f0a6c05b41e3998a01f20efc3990f220d7c1e241c586121b72084c3c5231e0e6408441b9874e430a0dbc69b068e0a820d1c491013612820bfc5410b29059e354918c82c303f419140d98d520c0c15c40d381b2034a0a8c27b22e9038e06280e282670314248809b098e1f04071410586ce40b2081c6f1217218fa080c3ff090d035631c823f0ba502d630b846b0ff1024e1ff827280f701ec0028c7100f6001464080d500f602d432282d50cfe107c10b80930916455c037846f1395035603d80b50c8a0b5433f8ff70412040420f8c4d13ad024e049867700f6107c10b8c4d155902d606a9153016a01ea06ac07b000a035463d4101812601ec2168209007e44b206ac2d700f60014169816901260a5414c8c7118d6322c394841d22a231dc8eb8fef18c6323c2bd810d190a1c0462d823519f1024e03d8093008a02d2049c093016b00146384093800a116432b8413090e475c245846708e215dc39491510126323c62b828f191631ec62d80ab8e820f7a049c2d305ae0a5414c804502d204340a0407b99e601ec23a8c6680f7404403d8cb908623b94633408f94362914618407b9a0201ec679895118cd01ee6798c671a06333c117807b08b2116c6768cfb0b5222e44f48c9480f711d48304063846a3352030c69b03ed01760eb81f6808f1f8c4468022801f215432e8d1e801719643a840098012023c005800f008e0ef488b841d1ea1003e007808f001607140e0806a803708d477c400b8602002404782ad001e07140e08047076e002c1b5835906da0a4c00d804f0096284c5648161054e1b148d9805d0ab225fc6ad4047808e0c04004808f055a0fe4005800f06d20dac1ac836d0526018403d82dd073a0e7c1da806300360414757854b1f5e136c2b780ab16e639f408c8e3880c70714035841d00c501ee180806100120dac0478047055a003c0e283f900160d641b6829307920174153801b23ea018e0928d6e80bb3abc2a584f100ba193a023c3010012023c00781c507f2002c1b583590526011c26d84f100c201ac5308161009e2b242b785591b720ed463e864e808f0c04047800f038a0fe4005807b0526011c1cd83c900c60ffc210841708c9018e27e86c50c9d011e18080610012023c0d383f9001601ec4af804680c300140f883c8808f0da41b5835906da368403080470202018c05a80d480c70dac1b68b1515aa018c04940b5843a2c9405a8ad682032bd458e821d161503565698aff016b0754049c7711595023e007830101da41c2030c4e515f9002e007831b0015017608981251921002e03084ed001e1acc004836906d60d641b683010526023c83884e103be13dc06a805d0ae6268400585cd23f627ec2a7843114c2024a02ec30100ba01840478eaf0202149422280b4820300241b5808f00c23abc1ac84f703c503562e08101112902d627b800906d60d640a840ab815608d412640ab8226049470640938d660a4c755843f073e284a005c00906b20dac180808f00ba16042228fd9001e41c4276836d038a01840ef800b0b6a1a1c33d80931d42068c11a83b51dfd023e27b8009055a02d4030805d09da003c359836906d60d641b68301020603541e4839d073e059c2cd808f0baa1384421408f801e0c0402e800906da0d641b583690d6613b403082ad020603541e4839b02ce166c1cf839d05b202ac05a829302fe023c2ce863f19c617bc1fa81b8820719ec8fd81330b9d0356004835906d602ac149836d06d2003c35984ed055a0ed427080d502c201cc8e181b70206059a06ac0b50016017427680d507a60f9442184370d82059c230852682cf00241568061001613b403d836906d60d641b6816681ab002415680ab09da01ec00786b306d20db414981e702fe338c8fd80d482ff00241b4836d19a62a1c1b5800f0d6601ec27682ad03fa0184005805d06b210dc218845d02fe2b24081816683fb15cc474903503cf)) (q (ReplayFast.packedGroup 6 0x1dc61e1867f129211dc4d9863714221a7c18886870c3e0f641e983d50d823f7c1d486e9142a438c2cc85ad106e220c8728a1d0d46230c3b0cd991a3d19fe1e18687056e19fc40785da8e330f4c1ea8f3a8cff0f0c38c82b686230f0c15b867f12920c444b0877712b10c4615b80d5078619fc4a487610d7e0f4c35189590ed6258c67683108ec325244ae877d12b1164635f844308620f6401284390dde271c2c846d78bce286233fc7c10786035415b83d30cfe1d8436b86bf10191d8606a83d30d82203236bc5e70cf6286233fc3c30d0e035415b83d3003e10e433f880f1b62020c3b886d715661dfc3b38a8122622aea36bc2b70dae1dcc3b09131156d1dc615b8a21143a1d6c3b88a2522622832407c443086217f431c47c1901e0adc06a868707860f4c12289250ff21f044b7898517ce1d9c4c686f512d615cc798480f84221a1a1e1c0d507860f1a33fc443086210e432c85f50c710f0e40786870cfe0f0c3e0835b060a0354221844108620f5c1e482d3073e1bec2658638901f035440747c1888610c431f43c38cfe0c1434380d50f820f0c1b8844308620f4c21c863d0bfe203c12c84871a3d203e1e98cee8ff3110c21885fd0c791f0616982dd04b203541e3467f8f82258c3fc80d507a610e44ac867f073641fc4a0864b1e891f063fc87c101aa0f4c360839f0786203667682588ff31f0406a82d105921fc612c83c68f83035415b896112b21dbc3ae895d12c61cf618481708b731b742dc89608e3325644a4877712c11b764ac830514311b5e3b9877914f91ae644190e48d0f03541e98f408cff03541e4460f875240ca2dcc76f12b90f3622183d908720f5429643a78d820c4637488c2836f0ba40db42cd8136387209ac6a50ba5048627d806681ab1c743e080d500f60f642218431004a10e41d381210c7a3ed431c823f059a08a41d3807b07a63db47d58f0d005e3e8439e8455026a192466d8614859b110c218871d0f82035403d81210c7a08fc1d3802508720f647da83d50bd20f4c1e6801f1eda3eac786802f1f4200cc22a81350fce24047d382cd028504862218431056e1c74188863f09520e9c3e083d70b721fc409043a787a634a2090c71d056e0c442548353088610c431f871902410d4e015801711a20cf64ab81c68243110c21882b70e3a0354188863f0dde0f541ec85e90f8211041e980290cc604842f3850506a627f47b68fab067a0cdc64386491222276408689ad074e43ba282ca9f0ec62a921a9c3d30c8e3eaa090c2b70e3a03541888663088610c431f86ef09520f541ec85e90f820f4c5548a9b155e27c43b38a1906a6268c1cd82791a6643bc090890486a708743268f1086230f641e985050c6e1a942ed870f1bb103ae4d189a50ede26a206ac7c10e3a0adc22183d308720f5477486d71a4e0354075854b0fe239142ed40eb81aa1c741e986d71a4e0f543e08f6d0872110c77482b708620f64012801f0c7a3ed47c6863904523e847fc802f0dfa1cf409084550c2a1edc3da881720321a1c48d829f1f4e393c07585ed05b2208c35c8353190e0b366a28dd881d708a415b84430872373c32c8655104609dc30786b90ef6287206ac71d07a61b5c69387c11eda10e42218ee9056e10c41ec802507aa0b342f686590caa035436e87f1138e1abc31e8f8d04ee09d401783110e7a19fc14f80eb1c9d1b7622184310c7e09dc2ed40d5888610c41ec83d311861ba406a863e8daf10e42218ee908620f641e983d511a21fcc36e82cd061a1b5c2f688c30dd6195437480d48dd710c41ec83d307ae34cc2e986ea8dbb110c2188a7b0dba1a9431c47f3859219dc36e47f1888610c41ec80250872271c37490988f831c741e98d290f811f7e1ff8a0a8f8b0fbc7c747c180f60ad23cdc5f300d5183e220801700521ba437a8cd70d7203043078a0c8f270adc846918b0e9f1ba42f3467f856e19fc4d9473d84520adc546873d14321d3c5548767155e1ba437a908d0d7227323a7d18b0d46273446186ef0d711cf613d904312b206b44e6473b8afe3e52388c441086213cc388471d842e1c4e00b801f208d1c4627c85468bb7176c5558aa90ee62862387c01f087209dc81146ed8dda29f4540876f14f11c3648689050def1dbc48446ed8dda2aac3bd8ab28ddb1dd43b88aa88dc328b451b877514611af651d8a370eba28c235cc2b7065e25ac4f8876b0efa27f483389f48d0f1bf415b896906ae273433fc76b0efa276483389d08cfb1ba433dc5e7155e1d9c554467593821db44ec4663931a26043b189848bcf179c3b5877d156d193e3b189ac8c87190c3b587771575190e55787611555183e0578d3e8bcf28943b18a1c8bb7176c510876f1439176e3be8777156517463be8a7c8b9f44c403e412188820f4c014810f0b9e44747b581211d05173e22083d30052043c09a811f223a3a322dac31501e904161828104823b04743ff81791569168600b801f00d1166e27b88ca856f0adc2cd459f802e007c84141e183c217ba2cec6af0399166e02b80051bdd165e2e082448b171ad415d457593660cec4ee45738ae625bc19b89b28ae70cc419789688ae3108450042b5888610c412082b48adf0be40dc423384663bea17dc0c505f61f14365455d825e18522acc45d047e18fa0c1c125030639322a5c42d147a1952297c78f0389) (ReplayFast.packedGroup 6 0xb364ea80d503462a5434f83d312c206b476782cd056e13e42bf8a80859b0f4c1eb88d3059a136435384bf14d6025406287c2859b234c1e980170052295428f82cc83470f641e9883881c7035415b83d907a6005c00f80e312ae1a942e685fb15561e0481f8a8081c7069c54a80e313aa1a7c41d8a8109d6295427c88d3054a1ff441f84df034629aa41dc2b703231e0455540e386ea06f40b3916312c2025405c88d305e2295434e80e303222a02071c8d309be038c535456387da03541e9802b002e26242b1883b152a073c0e588d104162aac3138f429077069c15b83d907ae0f544ab89210d4a2584550864315560bc40eb86bb20ba1e040f989f915021f6c146838b09f2137c40088d3018a29aa41cc6a50ba9158e1f6898901aa1f1a1f6c37d01aa0adc39c83ed0ed60de41bd802b002e1a8c2b181cf106f26043e3c3d308510fb61be80d50e720de41bd802b002e1a8c2b181cf0e661ba41e9898d13b20fb454c86270f8d158e1ec83d30b9a17542fe8d3287db1a8c06a87330dd22aba1bec20f01aa0adc4778563106e24241be87790eda243448886a30dd21cca1bec20f11de0adc1be883b12190df61be88e7106e242447d86a90ac6083c47780d5056e43dc488876b12090df647d88371212158c10788ef01aa0adc221843107a6005c1eb843900520a6c1748839115602ec421890d0e721a8c19684bf0e6643dc47a83210dde2444350809b0f4e0df4475876b1ca2393470887f50452114c28783ed0a72221c427861310d5210e10788ef056e20ee3bb8904907320dc27c8908906f083c4778837056d158e10788ef056e158c48488378efa24122b1c20f11de0adc2b188fb0f0224122b1c20f11de20dc35186bf07b20f4c00b83d7005214fc27c80bd11ea22ac2c68d1f0bbe230c0b386ef11ce158c4754837856e1104218854d121a153c3b984eb121120ce5548aaf0eb62aaa418c765155120b63ba88fa905332642ef401b80363d0a40cc4eb0179167601580170d561672261c36d203910a626184289027082c6994811802e007c0334799888610e41cd87988fe33e6c32f8f9c8f8f06bc769471d8c4a25ea2dec13702720f148c783991a7d083e107871d0f8d083e15b844107a6005c01483c7041e45d41b4835b06e2042c3f883c906120c1c2de47f187a6007c21c87f0841f0f4c00f8439041e0f243f8c39b073a020c6d8420f878e1f1c06a82b70056005c16882c906120c1c17e820f10223a943f848119d4a203e4c4880d930a1dbc4c047f187b20f4c00b83d700520dcc2ef88df017600623e3c43107a610e47a08f99090e11961ff84648f83159446a479387a610da3b8c017005202ec27680c08ec310c421c8760885310a47694761936e13d4243473b89f213d4034471992c22a543e389d48c572a343158aaa8def0f641e9802b002e0f2c2e682af038d1b5e183806c8b7b02ec21b870c8b231d8c54844338d5a12fa188c9cd13a21d8c4ec42bf94a229343b18a58845717ec03641fb81e63a0a06ac443086208ac06a863883eb07ec15f81f481ab08ac1e980d519de33b47a08591062207bc15b844308620f640158017004a007c21c89c704b210cc5088a190b7a3ad40e6908d0dd20f0c36b45bd834e06b43c989b284fb09f40d481ab138910ce1e980d519da33bc3f8422b87a603546778ced1e8216442e08eb50866096431b8f311df208ac1e3896e886716f421946bd94420adc1ea85db143224843ba8a150d0f28341f784df141116f618881ef0b3d10ce15b859101aa0f4c7a0867f086633b467783d70996110c218863f14621af41cf868706120f22219c3d301aa33b47a08cef07ae132c2de82b70886110421883d9005217ec31f868715522aac3ad8aaf073e417421989f1139a0cec798836f120a042c0898e768d0f035415b844308620f4c21c83c722ea0c8473b81130dee243233fca010bf6176a33dc5db0bf628c22c8c591088610c431c80d507a63d042c883af062207bc15b8017003e176c2fd806d056e16441d785db07a610e427c871121c21cec53c877715010e961d290a28b2303541e9859119de20322c8c0d507a63cc41d882b6878746240b3431181aa0adc1e984390d0e0c4433f877107861afc35187c10cf613ac26c84ef21c2347c12c88c30b221ba433a87190b3316644a7471987a617dc3b08f308cf71f0438c867b129618042fb8a4d145229243c083ef1486137c51f47c18d461afc149825911861ba43e089630ed625623e0cb750ff119ee35f83d30cf61f041d88f308f8307741e9825905a6347c4a882688ec30cbc38c89df13da0fbc4f1467b87a6005c01489430b32253c27c88ad017e026c71945998f0225622b1c32f013638f21e1c7710cfe0c44343861f056e110c21883d907aa1d841e18fdf075218f4302860321c611dc2a9859905ea1dfc3be8a79015e158c4988a63018e425c2d6c4e9149916662a98a9115522a7c4e887810b321a7c53e85ad015e158c42d893514ce40f4274914714a10f0e3b883c30cf60ada3b0c77107860adc33d867f0d0e0c441e983d70d820ea437490e30ec2132a3b8c67f07861a1c06a82b7088610c41e983d712921dc43fc86d70d821ba431e8ced09951dc61e189490d0e0adc1e9843907aa28643b885e7144a18042fb876914020fe450a8a0d0c8e137c7c983ef1411))) (q (q (ReplayFast.packedGroup 6 0x177c6568119193506de35786ef06c21cd2071c10f08820f4c014810b13ea0ccc07181b382263a0a071c3d301c502c615b801b041e2874030810f01aa0f4c1eb873901621ab425f877101c70ddc15685f68163035415b801b041e2874030810f08820f4c00b80291552179c87b80af0d5e041c060818280bb0274726401b841e0adc1be81b3003601742ed854300c20adc107837d0366006c02e85db0efa1dfc2a18a7880c3168453e405d80ba006c0d9837d01aa0adc030854309fa018e27387810ed62a12030c1b700c6069c00d837d056e00ac00b83d501620cf40e680e312421ddc54d89cd12b2075c174834700c106de02e8063003e06dc1e188d0836f0adc00d81ef0b32255c03181a7036614a41be833d01c61ddc3bc81b680bb127400d82b706fa13640318379067a038c3bb832d034e06cc015801707aa29944908711119627344ac8a9b05e61a6c02e449d92ae006c15b837d09b2018c1bc833d01c61de43bb81a7036614a40dbc9cd14f22a3434f81b70a82137c3fe8a4d14c620fc248849c867b00ac00b833d039d0de626c80b18366018c00f88d10e2232f2031c1b306fa018c058918b027a0362058c063003606cc1be80d5056e0f4c33a877306f202c42b14379856e150c1bc867e8ceb018c00d81b306fa035415b86750f86150c33fc6af21260d4a33ac3d306ea17de214898480c7083c15b80630bb6018c00d81b306fa0adc2a185d18b4216c62e88a788b431e043bf8aa886a70d4c542876714f90d4e3bf876d156d018e1a980630b33035426c84fd06fa06cc2a1801b056e110c1e984390b32139c44585f70df219543f844e7955e1db453c44d98d7e06cc1ec83d307ae10e41d2c5df1a3e1be43f9406386a61a8c1be81b30a86018c2d1801b01aa0adc1e983a50d0a32ec39a837b04f90e9635186bf07b20f4c1eb85df118613f43778675035a3b0c19789e70eda27f21a9c0630b46006c10782b706a627541d284d90e320f4c1ea8961035a168c1ec86430c0e3f7c1428eb489b31a7c00d82e9036614a41be82b707b20f5c273854114aa190c26f8a6b0922127442087ad042a262426c871120ba234c4fc832f0f4d139e15b819183222a021d2c1b3088210c427784f50a8d0ac60f782b086a7018c34b801b056e1de43bb81b30a520df44e68a7909be15045318a4d0922127442087ad21d613e446542cd89ea08ae27c85a080c7006c0d9837d041e035415b80630bb6068c54a87771519018e1ec83d30a86018c8e28a710efe2a42031c1a314e21e04546401b841e035415b83d907a6006c03185d503461aac2ed4063841e018c50841ab8eca2892031c01b03660df410780d5056e0f4c1ea8a1900c628842ed86251f223b4c1158949035a06ac4d984e712dd08ae10782b714321dd450683d308721a1c27a910b1f31018e1ec83d307ae150c50687690ef6289450e86c109fa177c1bd8d2b00c625ba00dc37d0056005c00d822b059a0de41bd81ce845708ac166c20f003628445108697034e06cc294837d056e28642ed87750c4a283426f85411412281424885b110c220fc24e422b83660df410780d5056e150c5068a190ed21dec51284fd1439006e0d9837d041e035415b801b0456150c3558735141a1ba4157ca250ed22862115c20f01aa0adc1ec83d3002e007c2ed89570d4a1c4411585cc80370df400d837b047a083c15b83d307aa3d0433f86bd1e75006e1be81b30276083c06a82b707b20f4c1ea896f0036288416682af0b9a19fc50c86bd0c523e42166ca21056e00ac00b837f038e255c50e875b074a289200dc3d907a644dc1bc8813003506ce1be820f01aa0adc0158017059a06cc510873906f20dec1a981c7039e1aac4ab87330e9e28621a9c20f0366288406a873906f61f1c4b741b3841e035415b83d306a61f141e58a1103661c047d447c587a60adc06a8353109e20e44df820f0f8a068c5088687129206b40d588368d0f17dc3008a19142a28043ba8686906f25bc1ba89b286a70adc37e820f0bb60adc06a883907a626fc37e820f003e28643ba8a0d09be28241a9883b11a10d4e10783d30056005c41b8f41047a0d4c0e74837856e00ac00b88370cfe280430081cc906f00ac00b86bd07de07342fb8a14859b0df406a82b707a60b344df883706ea1f14421823d20a5210e1e982b701aa213c41c87790eee0f641ea81a314f22a344e684df14c606b44ac84f5109628c40b98842909f3b4c3808ece909713d42fb8a3110870fbc54d483987a60f547c887011f1520de15b877701aa20dc1e982b701aa26fc3bb86fd041e00ac00b801f1072299437b90830cf520ee27c8cbc90730f4c15b80d50056005c3e28957039e234410590528f8b0adc37e867d841e176a166c37d041e035415b802b002e0b343e2873906f20dec41c81cf0d5619f4399483981aa1ce41bd82b707a610a44c2877f0ece25dc4c680af02f624523e2c2cd0f87083c36ac5db056d158e21489888a3f1acc2ea43ed819615940b440b186ea02c40c688d2859b0df41f6856301c60b34273c37523150b3607182b707a6005c01483d513aa0b3426c88c90bee18045558aa1146e1e0454084f909d6137c469851f14aa29ac04d83ef1c9113661e9801700521a9c52a84d911a6147c04d86d51c9d13661ec83d307aa1b5427d84e702e628dc53587c51541) (ReplayFast.packedGroup 6 0xcb40ea8497012f07e440787dd22ea416c04b890882e302340b88aa901720adc221843108720ac44ae827b090e203431f8629042e3f1a0b8c017003e01ac05c82b7011a038c218843904f6121c4068209042e19aa071c2b70ede02e402e808d017a0e7c06a83c707920cb418382fd0dba232c4e687a921ca203c441836f20b61c3404bc097087502f655b876f155d027627a8182811b023427a809c816309f44a98943035e24fa04ec22b011b02e4184805d056e038c0b8809d0d4e071410b808d013a13cc00b801f00d9027615b808d0dc202e4184805d01c605c435f839f078a01ec15a8441086200ac2a3809d034608f44ab8d0d067a1a9422083d907ae00a482e848302163abc4168904813b006415b809d0eea02c4521408d89f602e418484ef056e0174071839f078a00ac00b8029011a0694468836b06d218042fd80bd039603620d2c9c10eea2732046c29b01720c2415b805d01c605c435f839f078a01ec15a832d088210c400b80290a8e02fc0d28a43118229e404d81b303da1c0447d808d03560cf40d18e25035e29c20d9ce650c4a29c42fd8e62834b1a6c3ba8a4d119614ac270809b0ffa20fc271849f14c503160ea81d7133d02e606286d480370f4c1eb80b90a82006a062c0d500320adc1ea8a190eea283427584df09f213d45028a09116e28041ee8491018a28444ab89210d7a252450a84c705ee075c0d28844835725dc3ba898081c72abc3ba8a8480bb0adc39f805d01c620ca0c8c4e9002e007c099c4ed00d1038e3b1875d1565017639f82b700ba064427581ab01c606cc4ea801907aa137c27a84f914d628dc46983dd05da2a5449081331541038e275829301c506ce15b875d032213ac0d5801907aa273426f84f509f2298c51888cb013a0bb44908133153506ae52a875d149906460c8875d0ebe29e20c8caab0ed22a02099c3ef0265038e35f84430882005c01484f90d52230c37d839906b243bc05e816680bb035402e82b681ab0adc06a873f0c8503561d786d501aa2aec15b83d907ae0f540c889570d4a24844b0905d1542038c17881d713f21aec26f84f9051a0e2c53588d3018a418a0c8c0d500320adc54a80e309ea28dc1ee84eb14a9035615b80e301aa13ac0c882b70eee006408cc09d0231064615b8777075e0f641eb83d512ae1a9449084f90c8629344ac88cb1536137c82e869905e21aec0eb8a6313e21244062828d07160cd440082c70fea211c3d384c7139a0fbc33d88d0830728ec54c83dd14b1046627a8a30820f0d8c37a40f382f624d206ac2b7075e176a058c3dd14e1027654683dd1499006e35a84be80330adc00c801b0161018603182ae803703cc03086bf07b20f4c1eb8439074a0184351809d0036043c06a844107a600a439a86ef0216049471e811f1c2103ce03086a3013a006c08780d5088610c41e984390e721ccc1908182813b0274030801b021e005c0148106813b018400d810f041e035415b844107a600a407981b70216046439c8377030602741568429032225bc3b689768323005c01484f91031046607980610d520a4c35f801b021e110421883d9002e0f5c01485df02ce0d2405e84f90a9103ce15b80190163190c00c820f056e289402eca210eba286200cc0610036043c10782b708820f641eb802901e60064510805d0d52417408580b1141a1dd450c405d80c2006c087801700520174083c81d0181017610780f3003226cc51080610036043c06a82b707b20f4c1eb8107137e0e0482e86a7140a14c402e40f380c21a8c03d83a68033018400d810f088210c400b802901e60464279854f0182006208cc01b021e01840798017005202ec00c8107888210c42a684eb0a9d03ce030801b021e0adc22083d907ae00a4354905d021602c4071c1910eee1de453c40b180c2006c0878017005213e427580bd0f25018615b80610cf90266220802902161f0408340618036043c06a844107a600a40308099036e042c21b80d5036e006c10782b70052043c220810b07a602c40718377055a10a44b740e382520f4c0d940b185261abc1d38029021e110408583d30ece27f419981b3013b0a4c35783a707a60ddc15684291319026600d810f002e00a404c80c10966006c087801700520304356820f01aa0adc39987710dd20d4c0d58a0c8133006c10780d507a60f5c05889b305de1a5404c8739065a4394441905b069e10cc5024099856e083c00d807b07a6038c5128765141a14fc502809d013204a471e40e38dd21b04087844108620f641e983d70052177c46186ad140a152404e80af1c7a041c19c886f13b902c615b83d307ae1dfc3b3877d01621ab425f853f14f102c6058801987a6006400d40b18036043c15b844108620f4c2a480e301620ec471e40b1821e11041e98029016202bc083886f01e604644d7809d13c1046619981fa81e7246404e892281c71104218810f0a920f641e983d700521cbc04c80b10d8202bc82e85df020e32ac49880f313e102c652c809d13b102661ec83d307ae326c41440618036043c10782b707b20f4c00b83d70052287403080b10a7e294404c89d101820d1404e8c9b19320de204cc2b70036083c50e80610a7e294408780d508820f641e983d700520a4c0db810b13ea0ccc0718119119e026464d83798bbe38f208cc6af05260f641e983d7217a)) (q (ReplayFast.packedGroup 6 0x82e048810703b6082c30f81bd04ea002c0468369074a077417f821b07b20f5436887971fbe0c2e2108602802300ac00b801f00520044312890484eb0f641e9851e83b7110c1ec835303821acc0ed420b85fe0e940ee800b003e06f423789f70435041e221843104ea18e431f810704160bfc7bb420b8862110c13a8091011a0d6c31c80930f2e041c37a8323020e002c2f24107874a0244046835b088610c413a863901261e5c1d4879f0c7e04141d783ed03ba002c1eb801f00be40cc1058747020e0bec1c0829509963d4217dc3d907ae0a4c3d241078aca0f5c08382fb043601ec26542fb86ea0d8c196808d0eb20f641eb82cf05920c2c0b2868b01e21ac417d836f031a22ca1b7c38b184d0bee45b89b3143a282417d8a0483cf02440468105074a077400580170f2e0ea413481e720650d1e4b7834712d10c8e191857486b70ebc1f6800b1ea60e940ee800b060a086c1cd8091011a110c2188017003e18e431f85f50bfe01a41e0839b03ba110400f843900520d6c1b7805f2066042c1fc874b07e90ebe2188443075e06fc31f8274875f110c218863904eb0fb40058f52820b1afc36087968203069c1a981bd020a1894080410594322aa449989cc81230edc1d281dd0016110c21883d907a6007c21c83d507da024432a85ed075e17d431c8a9504ea270c75b409187da002c03d843908860edc77483a5002e007c1d480911ee63d42048c3a507da002c1e98443076e19145558431012217fc3008639152a2acc34881050eb23d4c13a8c2b06a63adc17783e081230e941f6800b0872110c1db8ee9155604141e9807b0c8a0f641eb87590e8e1a2c34686d315661b247a0888910ea198430f809087db0e941788104875f0f641ea83ae820b041406a43b780160e941ec83d514562a8455583b70c8e183c55d43b7801610c421c83b71ec217fc2438f5487c306f44ea43b7952a110c218863900160f4c7a28f651ec216a41088ebe874b0e9400584390886196c0f0801f20460edc4d189ad133e191c6df43b78872110c32d81e1003e408c1db8a9b155e193421c801f0787408c6df43b783c20edc552864b1b7d0ede3248dbe812717f404943a5874a0e7c1db80d483c30f641ea81e0874b0e9404683b780160bc421c801f204636d21d7c5f90bd90e9621c801f20460e94510817b127206340c988d307da2a021d2c439003e408c00583a50f1626dc6da43a5860a002c1e4437d941a05ec49342fb81360bea1bcc3b704950dde177913b221d035e1eb83d501ae134a1b1c69b0d1e27420f1c1e320450c860c788ce858f0b1c0c6818f14190b1e45b819311810ad60c788d684db0f4c00f8f3d1ea6270c752897b12fa26344b285a90c9a3b82126c24d04d909d679e85a91ea5082e06a83d707aa035c26985890ad104d6126902282032a545088a911266271206ac0d5011a288202ec08d00ba2aea049c44308620f641e981350d4a06fc15a400b8642085c2218431001618e4080832106c6002c0498a8d04ea10e400f902307a6376410491dc812710e422183d507b20c840b9836304ea196400f90230016082c3ac843107a60ddc544899b0c923eac1638093090d0dde1ea83d9064205cc3128aa1088a26a21b1c00b088610c431c810106a70d4c4c4871d13010d4e31586290c4e2a52080c00507a63ea4218843904e604047e3420b87aa0f640b98443086218e421c80d5011a2aac5108a95154209ec13c89891352196431386491fad002e190844308620f641e9843907aa0d4c3ac80d5011a01745108abb04f609e41cf863f001605cc2e686590ce21d42005c44307a610e410585f518ba002a1a9c2b70642085c190844308620f4c1a9863f14810d4e1788321003e10e413a834fa04637a2090c017003e04840354349802e0d0600f907910210cf613b8996866b19245524323868e0cd44d74321802e007c823801707a6007c232806a85e3164c4db413587b20f4c09a42c78c923f2215ac63f0b99072e3e987bc838b14740e54037806e0712030c57700c10ac61858340855f09048bf40b587a202d2146c76b143d09f601a83e084571e44652420f8d4614ba0fec413064507ee23c81fc83ef0e7c8d5408d8dfa02320f6c51d1819072e34184c8838b08dc26041b788aa1f9a0d9c03123a106ae20b84b4834b47ec4eb41a3883223e20c1c6c30d11048e08f812282e308c448b416d88da144a075c45311b1038e22988cc812f0f641ea8bee811b0adc04680970dd903467528976817b042c75740b9835a2a6204bc171011a02e402e82b7003e02f41cf80970ede038c07589cd21de1c3427b88cb02da24c4898856511420342075c09702e20adc3b7859b012e05c415b805d011a02f43b780b9073e060c1e2832d01d6416c35c4183812e05c415b805d011a02f43b780e301720c1c17e83bb11962734872888320b603ac19d86f513e103ae27085ac812f0adc046809701d6060c0b883ff0032007c04b8439204609ca04bc08d056e017405e817107fe006400f8439012e09cc45085ce812f023405c82b700ba02f41cf83c905fa274434d83d507b23f7c54f80d5060a16e40eb8307119e0b9c1e3832d03ee06a404b4171811a02e402e82b7002e007c05e839f02e20f2418286d68307023405c82b700ba02f41cf83c905fa274418388cf01aa0c142dc82e7078e) (ReplayFast.packedGroup 6 0xa8c52f40c592320a8c4de40b981720c42048c1a707b20f4c1d385d3062206b42c88a988047002c06681ef00221e4403d820f056e008c00587910b3e083c03d82b7005e16741d38ab7012206fc28286471ec2002c1d380911ac21e4400c801f087201c41398fd7112e1c3c26186ea804707bc349802f0b3a0e9c0df91e50a090046066800b00f603dc08082f90d2603140b981b9001603341e9807b01ee04040628023037e05cc34983d9034e410c2e28011151206b44e44023819a0404349800b07a601ec07b80c502e6008c444887507b2199430f81db034e471407b800b019a040403d80c502e61a4c0f782f9185619141ec83d50c0a054c2f741db8d2615ba0e9c1ad037105ce3b1877b1509031634981ef0f0e07dc1d382b70d561abc2ce877b14e227040d6802f236a0312080c0f7019a26dc03d81ef0016007c08081f7074e1aac357859d152227440d68eb711423642080c0f714fa03344db807b03de002c1ec83d7156e1da415b81010d8606fc0b981610fd618320dfc3d907aa02442f4417387fe03341e989b700f603dc53e8ab70ed20adc00581ef02021b0c15383d907ae17cc54881610d161abc2ce89d1035a3adc76f80711d9905861ec83d50dbe1bbc27889f5134a0e545534101956e0f4c03d800b088610e432a8a9f0c8e3d546aa8fc91f3a0a9c3058fcd07fe01c207bc0cd03de0482066c44307b210e41ea80cd0eb2040407b816104f2196410b817282c31e6418283c881ef1d6424c800b03ee07840b080f7037e06f40ec84990eb2058407b8439003e09441e140f78d8e078400581f7003e10e413d827900f6198c81191d3037a076464680f703a506f632789a282c3078400581f7093206f413d827902c2474c0ed86bf153e2adc4d289f50c9a087467341db84f609e403d81e103ee03dc0ed89a3135a267c32381d283b707840fb81d303b3076419a8aae83b3192c3268a9a82c300644c2888b0c0217f40b041d384121fb207bc44107b2005c1eb8029065a0db41b985df0182042c75788e3120a23ac480891101ee237a0dec1bd037f0e6c81941bd80160f1c1b8835f065a07840fb81bd15522a7c55b89a513ea261407bc64703b203da0dec1e1001607dc44586010bfa1fe43b0826c830b0b741e4416192f60f744b84101819a0d244a789590ef604844ae40cd819a0404389410780f623da080c00b056e085c182821102020dc422d82dd05a6041615382468203002c3c889b707b20f5c67b8cf3054e23dc75283c112ee0e740be891481ab29c453e89c10d220dda066c00b056e1e444db8787003e10e406680d504f20d3a06ac3d507b202442f4895912c625543238fc8819b0adc0058791136e0f4c00f84391b76225c7a081850e4e025e1e0891d011b0c14408404794fa064c50e401185f2075c02381f88017002c06a8011002e007c03580670242041202fca05030e23d202ec8bb031a2812005c05f00160bf404689b700ba0e7c3c583c880bb0234178805c811b110c02f80cd06d20d64220800b011a1bec21884430c7e3d4c67b82fb06a502361cf805f019a0d642218369086218fc014844106d6042c17e800b07921e2c2a6808d121a262475782ad1d49023602f80cd06d6110421882fd073e002c1e4878b0a9a1d6439e801106d20d64014810b08860234360863f002e007c080893f130a237c7a9868f063a025c1a941018c523d4a046c431088618fc220802b155624144c0808d1d4a1e2c686854d1d5d033602f82fd00160f0416d80090201031653e8ad9132d017e02f80110e25025e033802311121f8417c800b00f6004400b801f08720c1c0fc81d305ca03343cd81d703a60be40628a9b18561914138405f8022002c22184310056005c02f8639039a00bc12480b080bf017c0058097020e058204bc097002206f408782290b46002c1e98f41002e007c228803500f21ecc413908304f906f622184310c7e1bda0b0c2b70dda01743868099022639fa04bc00b012e002c083c2f11ea1041627b879e820300444084097878e0352049c399064902462218017004a007c21c802907aa10b41fd865480bf0484008c00b088610e41d281dd0122023408381bd03b6069c080839b012606fc0088105012e1e2432a826a8023007c0088625139a0d3419d890500be27c2008c01f138a0d3419d801113d6017e0b0805e820b02343ac81e70c4a2a4413789c481270e94080839b060a076c0d381bd020e0244046875900160d4c0498105065a0f02082c1050c52079e4e6826f155104164b4826f130904060ed81a7037a041c048808d0eb204041a98093020a18a450c89cd22fa2aa2082c08d0eb225a44c2834704dd04060ed810701220e940ee800b088610e40df8101012e079c32a83a5012202340ee800b03ce1d1c048810703b60404046810507b20f5c369820b80f61a2a0f3c01f087209320edc07b03b60e940ee800b060a086c1cd81070c3e0f641e98017003e079c2ea85ff0cde157a0f3c1070c3e002c124835283b7024404683a503ba002c0ed830d0db2086a0edc1070c3e024404683a503ba002c1ec83d307aa1e5c7ef81db059219dc10d85d50615076e0ed82cf074a0244046879707520414083861f00160f4c12483530dce0f2a0edc3a503ba002c0f3821a837b041c1d281dd0016007c17f81db037a086c10589f70571)))) (q (q (q (ReplayFast.packedGroup 6 0x2c22083d907ae00a404b835f06e2042c05c83c905a20b2405980990bbe3abc46f40b9812e005400583d907ae1e444db8cf719e623da03bc8f500ee25ca04bc015012d02ce00b8029140502661b8836d05a20c1412c8d331d490246085818a802b002c00a8791077a1e1c0128011088210e4014809911f6290c0c0816f1182024449340998312004401288f5002a0ef400587910f0e110421c8029031e05f445588db0123136c2b5911d07e9005600a82b70166024404c87690ec629f204cc83114f102460488017003e0262059c01500f6002c04886ad074e0adc00b801f150a2abc3bd8ab7013313cc27780688123005403d82b70022002c5218a4d0ed21dec52c8a51011b1a8c1d3401580f6005c012801100160f641eb8029011a064452c88f50d820e7c8718099018a03044dc81d7136a00544f085830672124a046c73f00f60adc00b80250022002c22083d907ae00a40488763011a0db41af8371021602cc2ef80b909d613e447a80bf1d5d02e648487711d5d02ce3b1873f0d7e242403b8662811b0adc008800b07a60f5c00f80b3059a023415f40b3804a0044005853f14a223d43b087168123004400583d307ae007c526853f011b1ab425f84e90fed00960058017003e0dcc048807b011a08ac012913f01650236048807b011a002c1b98011002e007c521854501261ce401280b3929a0f12048c0b3011a002c1b980110eb21e1c3c8878f077229e45428a4314fa42d435680910126270404a88c105da443c34a88811106227c82d90bb0172208c4f340b98dca0cdc032833d12ed02ce046800b06e6004400b801f078e1e445218093118205d4493894d1efd02360058373017202cc04680cd078d02362bb89b7011a02cc05c800b019b1e1c15a408d801601ec066802501720dcc04683c4804b0dcc221844108620f64012843905ba0e641ce89c71a7d0336059800b06e6004406b80cd07720e7c39c854514b1035e05c808c819b02cc05c800b06e6004400f8439078a1e1c4088a5904f21ab404890231b3902ce0058373003e10e406686ad0a8a02440a1810105e202cc33c868501ae0efc1138d9c81af002c06683730a8a11040908d3f073a02e400b801f129a0f02059c00b019a15141b98441024234fc1ce80b3017242d43568091012a050c08087590f1e04342eb861f01ae0f0416882c9054d035e1ce857708820f641eb801f087201ec34582e3121605a4811827901ae21cc3324121801603341b985450286040435683d7017202cc2bb83d9003e0a543778399095a1a2c36282d11ffe0f0449b84a8821b260446589cd15520bb421f833713e205e4377832712610406356809108820adc2de87690eca0c2455440cd802202e40c788ba8173002c1b98011211e024c4dc810114b202e487980cc82031e1c8a140b3801600440808307211e111c08687590f0e1e3c0498a4d02422962049c0b3012504864dc8993141e2942086c10100160dcc008844121e644fc1cc8d3f0a8a0332080c00b10220dcc0a8827b08b603de16e82d3054e0de206bc8850642443c0b5894281731d643c78a51221e220444f80b9019b05f449140b981fa278487385530aae035c51f40938d5a02461e983d70a8a12fa008c0cd03de005c00f80910016004484780668013039400440918122004607b8011120a062453c4091802203340058101017202444e6800b0022026c465830701ee26dc1b980cd03de051c38a80931efe1c4c0028de88127002c1b98029012618d205cc10100160dcc01480b9060e43cc1e283990c6902e605c80cc81230f641e987590f1e273455486a106ee069c01181ad01222a32080c0170052262a07bc017019a07bc1a040b983de2042011c9cd03522602008c0cd03de0484066800b00221e4403d849908820f6400b83d7005202e401180f713a20bac0a98173119e0c1c89f810103be0dcc36080af021a07620b9c1bd0549040621c801f019a002c008879100f602e401180f713a205cc03e8ab702022694175815303de126422083d90056005c1eb8029060e3ff489f844706ba0dcc0e38c5f03b3242406081d78bbe3aba0b9c2eb02e606f63fd87e103e905ce35082a1054a0cb487988ce82030bac0ea83970c9604020a9c3d907aa0b641c4839b0f320e7c4d285ef03aa0764080c21f03e503de066800b002207bc00b801f018a0b6c0048066818b1e44261402380160334008879100f602e415b82f90ec6008c06286af074e1b340de839b098503163c889d9073e438c0578a330aa60312011c00b00221e4415b8763019a01ec01180b903de110c21883d907aa03dc355859d0c0a0404114863d0456054c7ef891106960c3a0a9c22905023a92080c79103de04041cf81f721c628cc8da85530d264394366914511022654162903d0989040615b898d21ca1b344418101037903de3c882b70ec61a4c03d80b9074e439436680f7110606f44c68101a0b60e6c13b82a51ffa235a07bc3a70ec60f641eb9145061e075c19b850513fa1b0c377868a81731e4415b83d907a6069c82180f701721aac2ea83a70c6e0c440d4866281ef069c1ec83d313a206b40d48a91130a024635588248047033400580110f2201ec15b820f0046069c82180910d5602e44e881ad152102e60d390430f220adc17c876301720e7c87180af1466154c06281ad1256) (ReplayFast.packedGroup 6 0x227c10a87431522199c35582a10d16069c6838d1d055e1752023c01500161e143c68ab7004a2aa432380290eb20f641eb82930d5e011c4fa86ef06c21a2c02fc2dd0649011e1c786e50e8622a4410805f05e6233c84781871211009600a800b0f0a1e343ac802515522adc54f8161008d017e1d98333031a242484788ce808f0054005878d004a2a7c36183d907ae011c4e882930d5e1a2a023c01500161e340128a9f0d8600a45548785156e1d641ec83d70536011c4fa829511ee0a9c34586ab1522017c1d08093091e261202fc025002a002c3c686ab15222aa454f8785156e004422184390cb626940f0864b0b3a0a144ae81ad1d7d011e1c783d907aa20f4372881b113e46943a18a7713490096014801500161e143ac83d907aa009454d8aaf071e011c4e6910f1102220c446889f20b6208402f8063052a0b544f885ef0dca0c62031c00b002a27343c286c300521d6422183d907ae10e434586ab151a08544c0883d13e20e8432d81e100c9017e014800b0eb21bbc41e89f0808f002c00a878500522abc1c786c305ea1d641ec83d705261abc34586ef13e21b3c446882100570ecc199818d120a423c46540258052005400587850eb20244023805f00c600ac4ec8943071e02544e280c31102061c0bd889f11ce246401280fd0dca26ba04ac017003e1e6a015c6c300c600a417a800b0eb20f641e983d70d2a443c4468821107a00ac355807b054e1a2c2ea86ef034e06e44a2402b8eb2443c441905b00c6017c014801500161e3400883d30056005c0e6860d07fe025414380b104de256c75a8343068a039c46f85431d7102560148759221e2234410883d0d2a0bd40058065074225140e989ea80cb00ac00b81cd0d86002c00883d907ae0a1403d88f70209018e02f80290eb207842fa864505ea018c4e286911855018e34a8c2a80bf0054005878500521d640468881113e1b0c35783d907ae0a4c34586ef00c61b7c1ea8187031a05ec02f908f11ae01943a18a77115d017e36f89111156236c03283010196402c471401b803613b4455405d8022002c02f908f00b9023601482f50119011e014801500161e143ac8046812300a400a800b0f0a1d640df8047954a0e3c02389c9030e0634480908f118d02363ac86ce808f0bd46898345065e24044f680fd02f624b2014c0110eb2002c00a8a190f0a2894023878d143a02541ec83d7012e1a2c37789dd011a2294442871511ee1104014910f13660974502801b012223ba04bc011002a002c3c28a250f1a287450c87590d5a1aac3578a05142226cc27288811112218c44f885d011a277404b8a15028a26441d0896f035e16ba04bc75900220054005878d143a286435789b30d562844272888320b61ab450280470f0a289404a82a707a606fc04b859d1292407c0d682a509ee22da04bc00b002a00443ac8a190f1a287435789b305de1a340f08645185502561498295136627741778695011a05dc452408d8dca0e541ec83d500ca1d0c04b8990808f004400a800b0f0a289450c844308720f5436286c31dd2282450a86471a6e35841f78570802b002c00a8047056e1c54390801107b20f5c3ce820a808f01ec0234025811a273200ac00b00f6011c15b801101320f5c1ec879d11ee005449d86ef0dbe0f540128a19144a27741ca84f110f62ebc4c886450129009600a807b008e0adc008809907ae002c1ec879d11ee24ec3778193004902364ec806187b20f540328743131e19143238a2b1391009600589b700f6011c15b801107ae0f643ce88f713ce0044506800b058e061c47d908f09260cbc4e04015804a01ec02382b70022002c3c183a70d561abc00a806114fa29e44e08a7109ca2204441888d10c6416c4108215107a25dc4f383a1050a265c0a282c714ea0ac41be406183260056005807b07ae011c15b83d900221e7447b8a0d058e00540768146808f00440058061011a011a04cc01100161e74153409393a20d0c4c240778d2626e2031c38f071627f2023c5d1141a28743bd8a18804b011c0128011001601ec1d3806180c2018c50640258022002c1ec83d7056e00943ce8106804b00940238077056e024c008800b136e1e7403d82a70132064c008896f092608cc7a9409980220adc3ce800b054e092a04bc6450c8e02565158a148127004400583d9002e0f5c00f8a0d14fa1afc03d85e50d161bbc4f3832f066227044bb908f08ee019a03bc07701260ada03bc6c70022025c03b40938016009400882c70126423c3ac8099032628144d9817d0d260bbc887891f110603f482d89dd0166051c04a83772176069c122857281670044005832d06f61c9c83a904b12dd02660058011058e423c50689c102f6443c493888d01fa208441e89e6808f0094008800b0d1a1aac35186af008e02643ac87230e3e051c04a80b3032629c44e080d5034e06bc1278976816728444d98377034e06bc127896e808f004402340998016004415b86af0d5600940158017013228341d885e506f61cb40e780d08133004404bc77b0efe2862012c011004a28340c388fa80ef00442d88a0c804b00440c98015831223ba008c011004a025c16982dd002a002c1e3879101ee0a9c3e488df031225da008c09705a60b7400b80250022002c1ec83d307ae00a41b683710bbe01dc35684bf01da02ea04bc015004a)) (q (ReplayFast.packedGroup 6 0x3c6a0e7c1bd1e7902460488f3d0fae071423687410afa3d447a680350256073c11480791df632c43d841cf9b6a073c4f48e34839f04ac2848983031a212421788350096429c2b041c580123d52048c1bd0fae07040028da1079e00d40488de51b2232c4095822d222102466f28de90256024437e800c838300240dfc0051bd906f60028dd28373040c5f640a388c61cc4634813b03da028a0d6c251058106a609885cb2036017a0b8c1711b41068e01982371a2d06065fa8767178905de204817703010646217843c82c314340b0405f889a017a005c013001505e62288178831b113412b418b88a6201a08ec0390239062617b81f8830b19cc34087368017125400584d28303416426882e482f70eac00d4179806a32fa0bbc6c51205023e50d808f140e0a343b78c2e82e7049c04c416f9a1e016482c82030db6215a04cc44d013105ae0198351036a12644d3409994ae213402f4009813200247a84099800a02620b2c041082e129c2124099801237a203fc2311df5017663f81510ea6152a014c29f0aba00dc01487b2801301742e08211052e205403f823f158612e41408263001101fe02e910d1b6901de18a8e2b1179017602e807b000a3dd46c88dd318ea36842ad803508a2066411685eb1ef201dc3f28d6f01ba124c03c829f006e05ac3d9405d80ba01d46da807f0c321204774804b112e01f40aa809902ca178c7ba8eb71e7a3bec7a68e351e9e08b42e5901b13050266025803d0131059623185210151017602e8db513d21204025807d02923dd475b8e791e7a3bec7a68e3508a208b48d740a7860e01ba02ecdb500e6120402e804b05ae0b4c03e80a702c905ae3dd83dd000105a665e904d2179030601980311c3d026604c80c082c315fc37f853882a719646e7826882a30b6451e8dce828b10543ab41438bbe1a2c172831f0709046e11e811a8243118c758411b9a1a04f415691d882331cc409e8243055a0e141c383990655045e28d84aa819b1874066410d822e143c071410788c20fc2082c08702360292080c0051b2503f62f886fd0f2d03de14f812f000103ce0028df2819b148c04b40c788fe1c2a059cf750496068a030c1970059017624084630c3201740548ee900c21e84059401788c6025c23180cd002e031a073c5112109035e32087a12195035602b83b10bc9034e28d847f012d03468688546819b1cac62a40c7838a409200bc5810e4a452436c8b2d0f2a129400b8640818b0bf415940c39b4e001477f40c18dce0b0a05fc04b03c502ee00990be817304b41fb40af882e010405740b38e6218e2058c23d04fd02be25b80ed118a01bc54981c1017d002e00580d28153002c65740a7801611f2051c00b0b6502760058ee48133002c47840978016112a04ac00b015100b6005802c812713cc30440918486453a046c03d112101de12082171ef213fc14080e904bd019602591888013082411f803f0b8221dc6c3800914d9018e8af820680c3002c2318caf05be091486b405f893614d202ec6190902099477485dd00161864240807308c60f7c7da40478c66171c0da402b8752194c52340298f764082012c4071e1e2a2c0fe8a2709b61002000c0a70002028a011c3dd00e1007e00581e503d600b200dc00b0de62b043a940198ace1bca00bc74909950056226800c80230b440c2400b8036006400a8011002e007c508800b09d628141ee829880170044012801f13660a2c00b8a110046006c00c82b7002a002c22184390bce287437480af0d6e0bbc014891f140a0f7450084dd1412031c84b855321ca42e43a9888107120ea41e68dcf100226442fc81d51291007e00b802300360adc00a800b0efa01ec00f80af074e1a8c079401f80360adc3b58019002a00442f384eb0139005e011801b056e0054008800b002e007c355807b074e179c27c895700cd008e0088a190016005400d82b700462aa43b38aaf015e05ec498402980360054005844308620f4c1eb86ad0a7e12fc899873713e61dc2011c01b0032005427581190016005427c88cb003613ac52686a30d7e00944e683d907a60f5c4ab895900f605cc34581a7004618dc62e402580360adc00a801100160a4c35783a7004a28645578767155213e40c688ca804b002c3578293074e006c15b80150022005c00f873b0bcd006e0058015004a017c014804705ea1d64032838f00c2061c0c6801b00ba1a4c031802b00ed018640f888500c1019602f8029002a002c3c28187031a244484788d680c30234023405f808e00a400a800b0f0a1d6402f89d9221e2234410883d13fa01841c6893d01fa061c4884061a21e2234410883d13fa0bd4689834502f6244407e893c80bf017c03080290016019403bc9f1030e05ec48280fd12610196023869500520bd4012875900c7191c61540618052002c4d7818702f6239c07e891880bf00a41c78047002a1d643728063139a017c030406385ea0cbc689405f85ea22944548885104220f40c688b10d9613b403b4047804a00a400a800b0f0a1e343ac8aa9156e191c1c7804713a2017c4fa86e5234220f202fc029002a002c3c680470f0a2adc0128aa90c8e10e422185d90caa1d641ec83d7052a1bbc03183650742269402f868b0d56111454840638dde0a544e882e9071e1d64221843107b20f4c1eb8093130a0ecc40f881b0f56) (ReplayFast.packedGroup 6 0x6fc6d0411b81fa124c11c8033025645e43db88e1032a06946f481b11bdd03f611c8033025645e43db87a311c237a410b80fd1bda06546f78da1077a0664086d1851ed103f66d08de9081a37841968239006604ac8bc87b520321edc3d188e10f62044422b8c7318de184c0cc8f690f5e02841288de7072203f46f78701021a038c0b08ccb0c66243c285869d0b4a420207ec3bd10b23f943a58435149603f40c5411187fe09cc08840478c2606640234111882e374a084c9a11ba504062058ec5001206246f38005139d03ce0278fba81cf048477d822d01ce1e8c3db84af1e7a11440448f6f1c69039e77d822d0332185c6da804b0242126414e832d01e241140dc83131e1238d426a80e7095e3cf2073c1251df608b46da8cf1079e11441a881790112169c2d583ff0f621ee48a08efb1e9233d47a78199045a318482280b502da095407340038f9e1f343d187b500060282055cd6f0936374a031c611154620141e78dd0809f013c6db8f4d19fa302c79f807b083a0984438803f1c6e3ae409280631eb6184411c85a911ca3d6432f818280c73d346db89511eb1013e03d80051bca31e420e8c9f009e37d48ab892f23ae119c6f8808d0202042403185eb01e5018e0028df91ae2018c0558d82821300146f2804f1bea10742458e850c8a090407480f280c700146b881251bf2371c0a3806307620a7c11b8b1915d6140c1838108811b10745e88a0b041200fc11f801d037a08347f0404f800a379464f8df90c8a184432f808d009e03ca046c0050202379411c808d1baa2a2c02285a30faa35c2046c0330472115c2d4862f10d221b441387b907c645e40448499021e044c6b8808d1b0500561e7801481b7044466540d5825a0352048c0ed07d200f404580db0122046c09b8142812305740484059859e0b6c02c8176812314946d180908233118c09e81190e620e4a0c1d0d900ad02ae2be80aa81d3085c7bc8281050e03a407784f90736060c0ed41d98a6609ca0ebc41d042e3de46c4887e834b1154308823b200902de2d180b7038d06160bc83ff0189054609483fc823704dc14740d58e720f1c02b80d51361017600481d70b1a002422e81851e560024239861900ba046c0a881a4830b164c24440a381de03a427c82051375017600484730c32046c02e81d90482061426b852d21c5016e23985e1111e101402d80a2812f01d4290809682a3152c0a890e282370024239845d0c32156402e863881cb0c542494043827a046c156823d1dae12f425190e901ca010a0dec23d0379076e20f8526823f23cc66541078482041a048c52520ee3272027cff7041200fc20f9125009e3a8a010c11f0121002e010800a834b06947c641d983fe0022054c1a50151075e1f9800883a73fbc0044077846201da08ec49b0239044647981108397115453941c18a7a108c29b41a588ba00220abc411042e2664037804f8916013c27c81a481b7133c0ab80da82870aa46614043855a010c09e8142837f184c53f412d8bca04b402b41bd83460a1a0b2c13702c906e6063813b02b605fc7ec40bf88fe02fa0d8c5a3042e19a20d1c3bb23f906266588849130505fe189907a82e3163c3cf4003800645e20b2c2ad0946368c4f790e905120b920b1c52512e9054e7bd87b122f500a60188028825f00fc8948066825b1c0c3828f5a820f1c6c31f410388be188c1f540d1885e031667b80be805304bc01440a3886a054a04dc455034500de0b28555020d004601b80111e9d024611885b48093118c398824118ca334c0684037802200146f34011809200dc048857d0eb207143a080c50022124c1e380d50146124c094875901aa0f1c23180091b6a040c04d86f1217218e42cb8f5081371d641e38b290272150c0bf8e35011e308427c816701362b12081c009184a1d5485083ab2375028e23187590012040c03f8bca802300441148121096212cc2318731027607b424c87e919ee38d481281250c72168c1a84011853a04843ac84eb0fd21cc423180090206028c008808e818b00dc02481c5018a185c77d40c588da1d041e7857d08a204b473c409b8136303a051c4630e62048409d90350c7607b4358902480933cf401bc005012206f400480a3092606fc0248163018a08a411f8036818b01240b187590012028c23181030012124c0df8741076209cc6f483ff1ede124c6b781cb1b2208dc14f8bcb018a2eca0b1c0090146124c0df87410eb21c5c6cb8163031208fc6c081711b210626231810316f62b442a1863f171a0ca419f8b7e809300240518493037e1d041d8857d0eb206e4114823f038200de23683cf08a2012401a812904e601e46398d911b421edc3d887b30332185c3ec87a302da1eec1109045100a094c18985111e1235bc01b829f0b56169c1ee81b1000219b43f181888383365c0b181c1232a2e020dcc0090146124c0df874108c615f43ac8103037207042be812904e608dc5a88de907fe364409c81ca8383365c0b18b8681470014051412d8a2a053c1d140a38eb207043a08c650892118c004824102061cc4543807b1bd231d46d087d3014636446cb8163045a2dea048c759001216540488493025a0f1c7a683b10afa1d643828c23217230943a08f54825b073c04884930fae04b40028de4825b074c1e7812d0e0a00340028da083a700247dd8d8d0462))) (q (q (ReplayFast.packedGroup 6 0x11c73c8123092601247a7846d031200543a28e350dfa0c4c84482ad01da20bc0f8803a8093143c30b83cf0002001467b807b009611fc7628f4908d602d440287bf0fa2212408e815f112e38d4076812e808f00040028f550c2e00ac79e8035079e03cc09587d7009603c40238493046206dc03c8f4f005a1edc06381630f4605fa023c0010056001479e8f551d6e03cc0258d391c6a06246a28f4e8087178c000403b800200140258cf7025d00b600080051e9e056c73c402b800219740208005082e03441f240178002001467b4007824a044c70940038af605ca000cdb5000237ac0018f751bd1000e6e9827307fe00046f58de9042e000c6c8803508a231d463880070b460f7484886071bde00440648d9d1ade005c24982411cf618ec86b8f7905020a1c0f4802b019d005e092800918ea31c411b8615053e0ec43db87b30f6a205c3dd901906ae041405c86fd1b0237940c88521002d001e6f480070bd635ba003c0011bd637a40018d911ba600d42288c7518e20494003807906a222e43db84991bca205c23180d71bde00442c08a5d00921bf466f8492800f288c001cdd31bd200046f5823f007e082400485c104e639ec6d6898703760ffc0d08fe68003115c01d8d91008e00043db91ef00f2000c01a8dd2800700ec6c880010f6e115c04480af1add000601d8d91008e082440b91ef000e168c000898720ca08f414d84931dea37bc0018dd3028a37a2001c5a300e20ffc7828de88003014401d8d91000647bc00385a31b4235bc22b80890f6a40643d987bb00621e8c04a8047041200b40138197044a0c4c02187ff0002360414d81c9047a124c19d806700c2374c3ef807080cf14a429d8147213501866c88de50ca237a2028d1ef000e168c24c8023118a374a021c03b1b2200fc10480dd022201b2016c03b1b22000c8f780070b4636846b7845701121ecc3dd87b11fd600c440b87a3008e00fc1048dad039a08f414d8493008600b403a8d81010e0c5425d916b013d010e0018d6f08ae47bc04487b30f76001c2d1803100763644023803f041202145a680a501ba01840368de5082e02aa003c0031ade238401d8d91012a011c22b8c7518e2239431980071bde1c0c32f84931bd237b488b823d0412007402681a322e6097c43340079b42000c6b7803b1b22025447084570c66010c02884931bca1e8c01f820918ea31c40038027032e00740cf8077044a3da46c0831304a2433431a828500ce032c81540618076364406e80a120bd001e001803b1b22025447084570c66010c0288de50dfa0184056800701161b646f440ad8076364401f820918ea31c41dc83bf142601ac050c3ff04e60422003c7a30076364410480a1000e0432050c493000635bc22b80890f661eec01887a30076364404a80470412027c19d91850445022e06e89a10b1e374c3cf807107fe140a030c03f041236b40e386b302ce2ac40b840519bca1d640018d6f08ae02243d987bb0dfa00c43d1803b1b220254023803f041231cc637832d047a02c41de82511b423da41118007032e066c18986e3038e0e0c14d813b013e02946c080df01c21a6418b8803210d010e04a88e108ae18cc0018d6f11721c246e984931b4200ec6c882090162094411e87a31ed2065c6d685c31bd1000e3d188e10076364404a820908ae47bc0018de51b42010c249823d192634342d181970c663da43808251016237ba021c8e10076364410491ef0006379440b8095008e115c38486330b46010c6f78ef51bd20a6c8329188808700ec6c882090b4642446f440038f4601446c088170076364404a8047041231d4638806105b60b640508da10086022c8f58de709260c54001822302a203d41288def029240ac2c2874d075a070c81889aa8143146c6f38da1011701446c0803b1b2202540238209008647ac050849280c31e8c0288d810076364404a804700c2022c09e851b0926379c6d080a1822a0c5400140958c263682045c7a300a2360401d8d910116010c6d0408b80c204f424987a300a2360440b88e100763644023820908ae31d46398c6f18e236847f9831500060af4112815101ea379c003819b033a37bc0a5814d0b0a03ec28b85190116025450982e705562024832866d0b461c1c31940958076364401f8457012a00b482f80ad07fe040c2ad408b82fa2792030c7a300a2360440b803b1b22011c1048da10c26010c8f584931fe60c5400182bd02a203d46f38def0b0a05f458e4043841231d463881970342089402180e480a300ec6c8803f18ea31c403a852102723c2404589ef1b420c4c84e8a130c2608d40308224808f31d46388125022604a40958d6f1b02124c6f28521047a059201dc0470f4600ea023c0e31ba60444019823908ae31d463887b71056022403c8f7d1ade043c089812b093244ac6c08de500a214844f7403b8fb200ec0718dd30b5208e445c8d6f025603b401e8111152605ac0cc8da0807708e401980e31ba61f6447085a908ae00ec0238da0807708e401980e31ba6115c6d087d911c216a4309819900763da411780a10c6606d4175839103aa1b8c34d81f90fb61f743f788532082096a071c0e313423792071c111006608e422b812b22f21edc3da88e10f46406407e84930e1207440c58de7086a046c6f6812d1bde02e40718499085640a48ac412d90b2) (ReplayFast.packedGroup 6 0x10748a885090052015c0088579109206a46d986210f5d00a60988001083a1424226848b0aee017c04c81a91092168c31081d70f5e378a00ec001083a074c2848d6d1aee11a409581531ac9002600b8d73026200d40078001083a074c8a88dfd1c0236e4380857f00463692001c001002e009400e80091bb237ec6ba85091d0a3fdc2dd800280130004201800f03f611cc1b3807b0bc201640b782cb00123fb200ec00f0002016c6dd40178086003c03d80011be6106c2458df30002106c2398db71fda085c7bc84350145003e021802d001e009403d80290056005c0008c9f1bbe3774236850908aa00746ed861101d6197c0d988490472018c7fb8d8e803b000464f8ddf083a31b4742808d0916363c04d8dc3048203a46ec40178a12005c000845d026200e424d841d22ae0074233803b0319005e098850904e60ffc019803f0412282c03780dd002e08a42bd81a880670004284857b02e6168c0eb85ba805700a4007802500f635ac0008c9f1af610746bc8c59005602347428d630916026c6b4824101d235d2015c1d91aed00a600780251ace36c46df81891b35003e012807b008637c46b98db91bfe04c4000841d1bae126c64f8e01005237f410c80db001e36542d182290ad900a663e8001011a365401485a303ae37ea014cdd7117208b46d2402580f6010c00080251be231f46b9840f008e37fc0fe8a8b0932168c09384551b72327c70080db1bfa3a7401b8e471b2a00ac0148a9c804b00cc0008047004a00046d981571bc500ce01980478cae0002019c033008d00762bb801d090900ce24c8043006600b41e88455185221243d7804f1c12184c6d5404f9852212422a919906aa36a2019c00108b2103c02083e7008617242df802d005e11542df8499006604ac61488510f7201e411680c2808f07f400040438e52000201dc4550a5208a412080f90aa1008e309823522f61edc3da88e12032114c0e080230c6500b60278df680571174083402182a6367a00ec00708ea00742bd857f193e380200ec47f08e2000200dc3a90035005e00e80b7130d0056239845d20c20172008c0110936359a008ce3f1b71002621a842f1abd001e00380430056002400a84990002001400888551d4a073c4d084b701e63304060845500f23d3c3da901918510046003802b001200442498017039e114400080051eaa3adc77d80e7005a03ca00bc0070012005424c8001000a19744d080f308aa005c0d5847b1e9e3bec7a48c2910923d5430b87ae800f00ac0048015004203cc4d084b3039e001c01a803b1342073c00a84b30932000400284511cf23adc71a8f4f010e14540a7880b10be1f2c3dd8827014a06bc1f1403b8012008407980011342073c42a8463002a01cc23f85810076146c066861b121601ec4ce40218002001403d8e79008e3d3c23f802100020014004802b1d6e11540168efa808f00040028455002a126426680871c6a27a47a8402b8002012c00291d4801f047c0ca400980020014004848110aa003c0e780218082105c062401fa3063d4a008c0210022011c00a84b300920004002812919ee00fc04e8015093201cc00f847f022e01fc0c281ce803f00040028e350002001419680491e9e01440e78451079e00247aa846d0062118c0948cf7007e027400a849900e6012c03f8efb0c2e05e41a88ff107fe168c0448e790f661eec25284b1204a025c23d8f51197a0844015816901ba07345a6801f237d014625780148093000400a8855095e073a008c021008e0044000800500ca3d42008c021008e000402481cf10aa002400880f2809300040258005065a02cc7a840478002001475b403b80e6034a010c047004212cc00a402180f604a4023832d0076008409f403b80020cb40d38005048a0004002803b1342073c42a832d034e00542c584b1094a1264575829f194240941a885a31fd1011e0008005007604a402480471e99012600a84990002012c31887f7039e0ffc0bc4047802a12640e587b5203230a43d987bb0022005424c80010096010432e8417152e037407b8ca1017e3962010c129000200147b78021053e38d201dc32d11b900860d3832d046e091400a84b105762bac2a08bb1031e05f40c98abd16de2eb40ac891c8023000401081cf000a38d40088f4f03123bea008c5e3002100ae10880931979008601081ce8023073c0088021800200140e28854802300446c080051cf1004600080051c6a000400281cf1df61914008849900022154002802102023d22010c6170072143c22683cf08d602d401087d102ea2ad2010c50f0b6e1ffa00ac02b00020014008800910aa3cf2008c001000a3bec0158001000a005479e8f55079e215422880350c2e00847a7846d0022048473c8113218e3fc43d88e3500f204641168eb68023000400280211eaa0054000800500563cf442a8451079e185c7a78035092604a411880790f6211b440285072196004402b4021800200ac0028f3d006a1144025847f0076124c118812900f21edc3d887a31fd600846a28e788043251c81c802080770054000802b000a3cf442a84630c59005601587d701e60054016c0010096001479e8f55025600d4116861700f21edc3d887a3196231847a7825108fe3b140418f4902920a44016401581e60004002802b0fae01ec79e8eb71eaa04ac1e788550c2e)) (q (ReplayFast.packedGroup 5 0x2f2c008801d005a01ec01b8bfd0efa2fe201bc4f900de1b9c445402b80f60c6c60486bf00520362013c1931795003e007800700221d64012c021060e006c883400f800e10740078025189a001a007c023004a1afc003807b0022003c186801d002e00ac20e802702823abc57d876b15dd00964ed818080471ca402484630076001a010c0370041006e01b801a803f007c01c802500f6008c014402580f608d4012802980220074014841d007e00cc00b403b8b1a00ea013c01d007a005c013803380660f6c020c01d00d100ce00e806a80370c140104005a25e428400d4001802200cc00281350001007e002801e80772a0c0004039800a3a9201bc4a1000100d68038000806702a40004031800a015a017c267000100b644b8000805727fc0004029884e0002013d023000100960028cd0804700146824021800a0f2200ec04b0001006e0408000802f01f40004015891a0002008c4750001002e209800a801f000402a81dd0919000e001800102f6006c040400d800a0922005c0010082012c22c81fd0266446a004c00100a6055403e4005800a0002001c0730003000c0048015002e17ac00687011b7a003437e8001002a106c005819122ad002e0008015001a1bf420d800b150e455a005c229002a168c0008d990012005c0068705000617ac007849900161792007c0210002000c00a85eb008a0d446d8400b800603b401e8001002a106c1818027017617d42fe8f0f00161402006c009025600340018001002a17ac00b8759083600242948011004611c42c3800f01220352007c00d000600542f58dbd003a000c00a85eb002e00246bf857f19f2113c0074023800600542f58db88023003400e8035000600542f580170012115448d88510f72113c03c800f1b79003600e8001002a36640088021079e000c2f5800908aa36fc6dc800d1b3500860958008803b000400180150bd6007200bc015000617ac00b8056802b000c00080450042380c0118e05002a36ea011cdbb0002002420e800301da0084701845d008a376422683cf002e381c641807b17a2455c8f8806f0fee00bc2338dfb0402084c026809b0a120b946e583b51b4e09040d682828043000400480171c0e1c0400180451bb200d4095857f1b76008c6d3401d808a36c200ac92f0029005e64f8000801f08e46c54009808636dc6f985eb0007000c8a98000800700940048dd70006005c0078dd108d20f442848d6b08aa00c409880110042376a008d119000100260018017001e00041e7844d006a0024284841d03a6007409880111b7a15ec04c8e030b46075a008c017001e000c1e7844d006a002400e81310002) (q (ReplayFast.packedGroup 3 0x420e800d0017117401a400380f6004436080030052117400640098eb2001c005845d0012000403d80290019002e003841d00690026011866f0cf21cca002d153000d000600380110eb2009401180070022007400b8759005a000400c86c1002a01ec005841d0052002401991530026000c46a800523361d4c22e8c5d001e009c0a08aef223e0e0c6294027804600cc0098009021600bc0a380ef21520dfa007c023021e02f2000c00f00022c040c38bca8003001c20e8001001303b401e80408003008c3ac80070022007400b81470282002407f802b004e0b84337867900021cca013c0070eb2003c0138bed083a) (ReplayFast.packedGroup 1 0xe327c01880070002007c20e800a80030004003807b00221d640048005083a000c007800d00521afc047400f8042006c053400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31122 : (runProg 6 (evenMask 217) (s31122,get4 s31122 0) p31122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h52 h68 h70 h80 h85 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u7 := (R u16 (R u8 (R u6 Z355 6) 8) 16)
  have u24 := (R u16 (R u8 (R u6 Z367 6) 8) 16)
  have u40 := (R u16 (R u8 (R u6 Z368 6) 8) 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s31122 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1021 68),Z4516,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1848 68),Z5530,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,(R Z7166 u7 7),Z2693,Z2693⟩⟩,⟨⟨(R Z350 u72 72),Z3858,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4668,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2000 101),(R (R Z6154 u7 7) u52 52),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),(R Z7342 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z656,Z4172,Z656,Z656⟩,⟨(R u91 Z1423 91),Z5101,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2273 108),(R (R Z6478 u24 24) u52 52),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3172,(R (R Z7575 u24 24) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4356 u120 120),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1549,Z5261,Z1549,Z1549⟩,⟨(R u108 Z2462 108),(R (R Z7060 u7 7) u40 40),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3284,Z7720,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1065 u5 5),Z4548,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5724,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2760,Z7209,Z2760,Z2760⟩⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,⟨Z1329,Z4704,Z1329,Z1329⟩,⟨(R Z2141 u44 44),(R Z6204 u40 40),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2956 57),(R Z7392 u52 52),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4218,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1483,(R Z5134 u120 120),Z1483,Z1483⟩,⟨(R u101 Z2311 101),(R Z6540 u40 40),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3196,(R Z7620 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z866 65),(R Z4406 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z5383,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R (R (R Z7099 u7 7) u40 40) u85 85),Z2537,Z2537⟩,⟨Z3317,(R Z7755 u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3715,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1136,Z4594,Z1136,Z1136⟩,⟨(R u101 Z1898 101),Z5815,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,(R Z7240 u40 40),Z2804,Z2804⟩⟩,⟨⟨Z510,Z4096,Z510,Z510⟩,⟨(R u27 Z1367 27),Z5005,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2170,(R Z6370 u40 40),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7511 u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4260,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1510,Z5164,Z1510,Z1510⟩,⟨Z2368,(R Z6610 u40 40),Z2368,Z2368⟩,⟨Z3219,(R (R Z7648 u24 24) u52 52),Z3219,Z3219⟩⟩,⟨⟨Z924,Z4444,Z924,Z924⟩,⟨(R Z1653 u80 80),Z5453,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2580,(R (R Z7117 u7 7) u24 24),Z2580,Z2580⟩,⟨Z3432,(R Z7809 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3782,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1182,(R Z4634 u120 120),Z1182,Z1182⟩,⟨(R u101 Z1937 101),(R (R Z6117 u7 7) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7271 u40 40),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u16 Z577 16),Z4134,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1391 91),(R Z5084 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),(R (R Z6436 u52 52) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),(R Z7544 u40 40),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4308,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1533,(R Z5187 u120 120),Z1533,Z1533⟩,⟨Z2406,(R Z6696 u52 52),Z2406,Z2406⟩,⟨Z3268,(R (R Z7683 u24 24) u52 52),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z971 91),Z4480,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1735,Z5480,Z1735,Z1735⟩,⟨Z2626,(R (R Z7137 u7 7) u40 40),Z2626,Z2626⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1027 68),Z4524,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u108 Z1852 108),Z5593,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2697,(R Z7170 u7 7),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z434 65),Z3862,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z4676,Z1254,Z1254⟩,⟨(R (R Z2061 u72 72) u120 120),(R Z6161 u7 7),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R u121 Z2943 121),(R Z7349 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z668,Z4180,Z668,Z668⟩,⟨(R u91 Z1427 91),Z5107,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2278 37),(R Z6490 u24 24),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,(R Z7586 u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4364,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u108 Z2467 108),(R (R Z7082 u7 7) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3297,(R Z7733 u40 40),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z4556,Z1095,Z1095⟩,⟨(R u37 Z1883 37),(R Z5748 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2768,(R (R Z7219 u40 40) u85 85),Z2768,Z2768⟩⟩,⟨⟨Z486,Z3886,Z486,Z486⟩,⟨Z1345,(R Z4712 u120 120),Z1345,Z1345⟩,⟨(R u108 Z2147 108),(R Z6248 u24 24),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2976 121),(R Z7491 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4230,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨(R Z1498 u85 85),Z5147,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2329,(R Z6556 u52 52),Z2329,Z2329⟩,⟨Z3200,(R (R Z7629 u52 52) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z894,Z4416,Z894,Z894⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R (R Z7104 u7 7) u85 85),Z2560,Z2560⟩,⟨Z3333,(R Z7763 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,⟨(R (R Z1144 u70 70) u85 85),Z4604,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1903 101),Z5868,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2813,Z7248,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z541 91),(R Z4106 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),Z5065,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2197 108),Z6390,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7519,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z724,Z4272,Z724,Z724⟩,⟨Z1516,Z5171,Z1516,Z1516⟩,⟨Z2377,(R (R Z6615 u40 40) u52 52),Z2377,Z2377⟩,⟨Z3240,(R (R Z7652 u24 24) u40 40),Z3240,Z3240⟩⟩,⟨⟨Z931,Z4452,Z931,Z931⟩,⟨(R Z1657 u80 80),Z5462,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2586,(R Z7123 u7 7),Z2586,Z2586⟩,⟨Z3443,(R (R Z7813 u40 40) u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3813,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1195 u85 85),Z4642,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1969 37),(R Z6125 u7 7),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2918 57),Z7290,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4142,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1395 27),Z5088,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),(R Z6450 u24 24),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3132 121),(R Z7557 u52 52),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4320,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1537,Z5191,Z1537,Z1537⟩,⟨Z2427,(R Z7042 u7 7),Z2427,Z2427⟩,⟨Z3272,(R Z7689 u40 40),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z980 91),Z4490,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,Z5488,Z1762,Z1762⟩,⟨Z2641,(R (R (R Z7148 u7 7) u40 40) u52 52),Z2641,Z2641⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1031 68),Z4532,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1856,(R Z5676 u120 120),Z1856,Z1856⟩,⟨(R u37 Z2703 37),Z7178,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4684,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),Z6172,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),(R Z7358 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4188,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1446,(R Z5111 u120 120),Z1446,Z1446⟩,⟨(R u37 Z2287 37),Z6509,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3183,(R Z7595 u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z796 16),Z4380,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1564 27),Z5317,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2475,(R (R Z7087 u7 7) u40 40),Z2475,Z2475⟩,⟨Z3306,Z7738,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3661,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1103 6),(R Z4576 u120 120),(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u101 Z1890 101),Z5752,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2777,(R Z7227 u24 24),Z2777,Z2777⟩⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,⟨Z1353,Z4722,Z1353,Z1353⟩,⟨(R u108 Z2155 108),(R Z6264 u40 40),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2980 121),(R Z7500 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u6 Z689 6),(R Z4240 u120 120),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1502,Z5154,Z1502,Z1502⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,⟨Z3204,(R Z7633 u24 24),Z3204,Z3204⟩⟩,⟨⟨Z904,Z4426,Z904,Z904⟩,⟨(R u16 Z1622 16),Z5436,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2567 u52 52),(R (R Z7108 u7 7) u24 24),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3372,(R (R Z7772 u40 40) u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1148,Z4612,Z1148,Z1148⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5872,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨Z2829,Z7254,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z550 91),Z4114,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z5072,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),(R (R Z6404 u24 24) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3089,(R Z7527 u52 52),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z731 16),Z4290,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1521,Z5177,Z1521,Z1521⟩,⟨Z2381,(R Z6621 u40 40),Z2381,Z2381⟩,⟨Z3259,(R (R (R Z7663 u24 24) u40 40) u52 52),Z3259,Z3259⟩⟩,⟨⟨Z935,Z4460,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5467,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2590,(R Z7128 u7 7),Z2590,Z2590⟩,⟨Z3449,Z7840,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3824,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1199,Z4652,Z1199,Z1199⟩,⟨(R u101 Z1986 101),(R (R Z6138 u7 7) u40 40),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2931 121),(R Z7321 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,⟨(R u27 Z1399 27),Z5092,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),(R (R Z6461 u24 24) u40 40),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),(R Z7563 u52 52),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4332,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1541,Z5213,Z1541,Z1541⟩,⟨Z2432,(R Z7047 u7 7),Z2432,Z2432⟩,⟨Z3276,Z7696,Z3276,Z3276⟩⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R Z4500 u120 120),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1786,Z5500,Z1786,Z1786⟩,⟨Z2675,(R Z7158 u7 7),Z2675,Z2675⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1035 68),(R Z4540 u120 120),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u68 Z1860 68),(R Z5703 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u101 Z2729 101),Z7185,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4692,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6194,Z2117,Z2117⟩,⟨(R u57 Z2952 57),(R Z7374 u40 40),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u6 Z676 6),Z4204,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1467,Z5116,Z1467,Z1467⟩,⟨(R u37 Z2296 37),(R Z6518 u52 52),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3192,(R (R Z7609 u40 40) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u1 Z836 1),Z4398,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1580 91),Z5326,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),(R Z7092 u7 7),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3313,(R (R Z7744 u40 40) u52 52),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u6 Z1114 6),Z4586,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u101 Z1894 101),(R Z5811 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2800 u120 120),(R Z7233 u24 24),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z504,Z4082,Z504,Z504⟩,⟨Z1357,Z4730,Z1357,Z1357⟩,⟨Z2160,(R Z6354 u24 24),Z2160,Z2160⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7506 u24 24),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z704,Z4248,Z704,Z704⟩,⟨Z1506,Z5159,Z1506,Z1506⟩,⟨Z2353,(R Z6605 u40 40),Z2353,Z2353⟩,⟨Z3208,(R Z7640 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z914,Z4436,Z914,Z914⟩,⟨Z1641,Z5446,Z1641,Z1641⟩,⟨Z2574,(R (R Z7113 u7 7) u24 24),Z2574,Z2574⟩,⟨Z3380,(R Z7805 u40 40),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1170 u24 24),Z4620,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z1932 101),(R Z6104 u7 7),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2855 u120 120),(R Z7267 u40 40),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4122,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z5078,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),(R (R Z6417 u40 40) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3095 108),(R Z7540 u40 40),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z764,(R Z4300 u120 120),Z764,Z764⟩,⟨Z1527,Z5182,Z1527,Z1527⟩,⟨Z2389,Z6664,Z2389,Z2389⟩,⟨Z3264,(R (R Z7674 u24 24) u52 52),Z3264,Z3264⟩⟩,⟨⟨(R u27 Z954 27),Z4468,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5474,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,(R (R Z7133 u7 7) u52 52),Z2594,Z2594⟩,Z3495⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3835,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1232,(R Z4660 u120 120),Z1232,Z1232⟩,⟨(R u101 Z1996 101),(R Z6148 u7 7),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2935 121),(R (R Z7335 u24 24) u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4162,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1403 27),Z5097,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),(R Z6469 u24 24),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),(R (R Z7568 u24 24) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4346,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1545,Z5219,Z1545,Z1545⟩,⟨Z2438,(R Z7051 u7 7),Z2438,Z2438⟩,⟨Z3280,(R (R Z7708 u40 40) u52 52),Z3280,Z3280⟩⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z4508,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨Z1813,(R Z5505 u120 120),Z1813,Z1813⟩,⟨Z2683,(R Z7162 u7 7),Z2683,Z2683⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1022,Z4518,Z1022,Z1022⟩,⟨(R u108 Z1849 108),Z5556,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2694 u120 120),(R (R Z7167 u7 7) u52 52),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z352,Z3859,Z352,Z352⟩,⟨(R (R Z1251 u72 72) u120 120),Z4670,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2058 u120 120),(R (R Z6156 u7 7) u52 52),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2940 121),Z7343,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z660,(R Z4174 u120 120),Z660,Z660⟩,⟨(R u91 Z1424 91),Z5103,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2274 108),(R Z6482 u24 24),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3173,(R (R Z7576 u24 24) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z789 16),Z4358,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1550,(R Z5281 u120 120),Z1550,Z1550⟩,⟨Z2463,(R Z7062 u7 7),Z2463,Z2463⟩,⟨Z3291,Z7721,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1066 u5 5),Z4550,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u37 Z1875 37),Z5736,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2762,(R Z7211 u52 52),Z2762,Z2762⟩⟩,⟨⟨Z482,Z3882,Z482,Z482⟩,⟨Z1330,Z4706,Z1330,Z1330⟩,⟨Z2142,(R Z6218 u52 52),Z2142,Z2142⟩,⟨(R u121 Z2973 121),(R Z7394 u52 52),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z681,Z4220,Z681,Z681⟩,⟨(R Z1494 u85 85),Z5135,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),Z6546,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3197,(R Z7624 u85 85),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z872 65),(R Z4408 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1591 91),Z5388,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,(R (R Z7101 u7 7) u85 85),Z2541,Z2541⟩,⟨Z3326,Z7756,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,Z4596,Z1139,Z1139⟩,⟨(R u101 Z1899 101),Z5816,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2805 u120 120),Z7242,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z512,Z4098,Z512,Z512⟩,⟨(R u27 Z1368 27),Z5006,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2188,(R Z6372 u40 40),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7512,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4264,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1511,Z5165,Z1511,Z1511⟩,⟨Z2371,(R Z6612 u40 40),Z2371,Z2371⟩,⟨Z3233,(R Z7649 u24 24),Z3233,Z3233⟩⟩,⟨⟨Z927,Z4446,Z927,Z927⟩,⟨Z1654,Z5458,Z1654,Z1654⟩,⟨Z2583,(R Z7118 u7 7),Z2583,Z2583⟩,⟨Z3433,(R Z7810 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3784,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1183,(R Z4636 u120 120),Z1183,Z1183⟩,⟨(R u101 Z1939 101),(R (R Z6118 u7 7) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z7279 u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4136,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1392 91),Z5085,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2257 108),(R Z6438 u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3112 57),(R Z7545 u40 40),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4312,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1534,(R Z5188 u120 120),Z1534,Z1534⟩,⟨Z2414,(R Z7039 u7 7),Z2414,Z2414⟩,⟨Z3269,(R (R Z7684 u24 24) u52 52),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z973 91),Z4484,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1737,Z5481,Z1737,Z1737⟩,⟨Z2627,(R (R Z7141 u7 7) u52 52),Z2627,Z2627⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1028,Z4526,Z1028,Z1028⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5594 u120 120),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R Z2698 u120 120),(R Z7171 u7 7),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4678 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2062 u72 72) u120 120),(R Z6162 u7 7),(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R u121 Z2945 121),(R Z7354 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨(R u91 Z1428 91),Z5108,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2281 37),(R Z6492 u24 24),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3179,(R (R Z7589 u40 40) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z793 16),Z4366,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1554 27),(R Z5308 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2469,(R (R Z7083 u7 7) u24 24),Z2469,Z2469⟩,⟨Z3300,Z7735,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,Z4562,Z1100,Z1100⟩,⟨(R u37 Z1885 37),(R Z5749 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,(R Z7221 u85 85),Z2771,Z2771⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨Z1347,(R Z4716 u120 120),Z1347,Z1347⟩,⟨Z2148,Z6254,Z2148,Z2148⟩,⟨(R u121 Z2977 121),(R (R Z7493 u40 40) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),Z4232,(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨(R Z1499 u85 85),Z5148,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨Z3201,(R Z7630 u85 85),Z3201,Z3201⟩⟩,⟨⟨Z896,Z4418,Z896,Z896⟩,⟨(R u91 Z1598 91),Z5428,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2561,(R (R Z7105 u7 7) u85 85),Z2561,Z2561⟩,⟨Z3337,(R Z7764 u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3745,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4606 u120 120),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1904 101),(R Z5869 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2815,(R Z7249 u40 40),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z544 91),(R Z4108 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z5066,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),Z6392,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3074 u52 52),Z7520,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 Z725 16),Z4280,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1517,Z5172,Z1517,Z1517⟩,⟨Z2378,(R (R Z6616 u40 40) u52 52),Z2378,Z2378⟩,⟨Z3245,(R Z7659 u24 24),Z3245,Z3245⟩⟩,⟨⟨Z932,(R Z4454 u120 120),Z932,Z932⟩,⟨(R Z1658 u80 80),Z5463,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2587,(R (R Z7124 u7 7) u52 52),Z2587,Z2587⟩,⟨Z3445,(R (R Z7814 u40 40) u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3816,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1196 u85 85),Z4644,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1970 37),(R Z6130 u7 7),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2925 57),(R Z7312 u40 40),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4144,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1396 27),Z5089,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),(R Z6452 u24 24),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3136 121),Z7558,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z776,Z4324,Z776,Z776⟩,⟨Z1538,Z5192,Z1538,Z1538⟩,⟨Z2429,(R Z7043 u7 7),Z2429,Z2429⟩,⟨Z3273,Z7691,Z3273,Z3273⟩⟩,⟨⟨(R u91 Z982 91),Z4492,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,Z5492,Z1763,Z1763⟩,⟨Z2642,(R (R Z7149 u7 7) u40 40),Z2642,Z2642⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1032 68),Z4534,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u68 Z1857 68),Z5677,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u37 Z2710 37),(R Z7180 u40 40),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4686,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),(R Z6181 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),Z7368,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4194,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1447,Z5112,Z1447,Z1447⟩,⟨(R u37 Z2290 37),Z6510,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3186,(R (R Z7606 u40 40) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4388,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u27 Z1565 27),Z5318,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2478 108),(R Z7089 u7 7),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3309,Z7739,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3663,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1104,Z4578,Z1104,Z1104⟩,⟨(R u101 Z1891 101),Z5796,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2778,(R Z7228 u24 24),Z2778,Z2778⟩⟩,⟨⟨Z498,Z4076,Z498,Z498⟩,⟨Z1354,Z4724,Z1354,Z1354⟩,⟨(R u108 Z2156 108),(R Z6349 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2981 121),(R Z7501 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z690,Z4242,Z690,Z690⟩,⟨Z1503,Z5155,Z1503,Z1503⟩,⟨Z2350,(R Z6569 u40 40),Z2350,Z2350⟩,⟨Z3205,(R (R Z7635 u24 24) u40 40),Z3205,Z3205⟩⟩,⟨⟨Z906,Z4428,Z906,Z906⟩,⟨(R Z1628 u24 24),Z5442,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2568,(R (R Z7109 u7 7) u24 24),Z2568,Z2568⟩,⟨Z3375,(R Z7773 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,Z4614,Z1161,Z1161⟩,⟨(R u37 Z1913 37),(R Z5902 u85 85),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2850,Z7255,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),Z4116,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z5073,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,(R Z6405 u85 85),Z2222,Z2222⟩,⟨(R u108 Z3090 108),Z7528,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z737,Z4292,Z737,Z737⟩,⟨Z1524,(R Z5179 u120 120),Z1524,Z1524⟩,⟨Z2382,(R Z6622 u40 40),Z2382,Z2382⟩,⟨Z3260,(R (R Z7664 u24 24) u40 40),Z3260,Z3260⟩⟩,⟨⟨Z936,Z4462,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5470,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2591,(R (R Z7129 u7 7) u40 40),Z2591,Z2591⟩,⟨Z3472,(R Z7843 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3828,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),Z4654,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),(R (R Z6139 u7 7) u40 40),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2932 121),(R (R Z7324 u40 40) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,⟨(R u27 Z1400 27),Z5093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),(R (R Z6462 u24 24) u40 40),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),Z7565,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4336,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1542,Z5214,Z1542,Z1542⟩,⟨Z2433,(R Z7048 u7 7),Z2433,Z2433⟩,⟨Z3277,(R Z7697 u40 40),Z3277,Z3277⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4502,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2676,(R (R Z7159 u7 7) u52 52),Z2676,Z2676⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z4542,Z1037,Z1037⟩,⟨(R u108 Z1861 108),Z5705,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u101 Z2732 101),Z7186,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3877,Z475,Z475⟩,⟨Z1307,(R Z4696 u120 120),Z1307,Z1307⟩,⟨Z2135,Z6196,Z2135,Z2135⟩,⟨(R u57 Z2953 57),(R Z7375 u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z677,Z4206,Z677,Z677⟩,⟨Z1469,Z5129,Z1469,Z1469⟩,⟨(R u101 Z2304 101),(R Z6520 u52 52),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,(R (R Z7610 u40 40) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u1 Z842 1),Z4400,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1584 91),Z5338,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),(R (R (R Z7095 u7 7) u24 24) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3314 u120 120),(R Z7745 u40 40),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u6 Z1115 6),Z4588,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1895 101),(R Z5812 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2801 u120 120),(R Z7237 u24 24),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,⟨Z1358,Z4732,Z1358,Z1358⟩,⟨Z2161,Z6362,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7508 u24 24) u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z707,Z4250,Z707,Z707⟩,⟨Z1507,(R Z5161 u120 120),Z1507,Z1507⟩,⟨Z2354,(R Z6606 u40 40),Z2354,Z2354⟩,⟨Z3209,(R Z7643 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z918,Z4438,Z918,Z918⟩,⟨Z1643,(R Z5450 u120 120),Z1643,Z1643⟩,⟨Z2577,(R (R (R Z7114 u7 7) u24 24) u52 52),Z2577,Z2577⟩,⟨Z3415,(R Z7806 u40 40),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1173 u7 7) u24 24),Z4622,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1933 101),(R Z6106 u7 7),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2856 u120 120),(R (R Z7268 u40 40) u52 52),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z560,Z4124,Z560,Z560⟩,⟨(R u91 Z1388 91),Z5079,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),(R (R Z6418 u40 40) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3098 108),(R Z7541 u40 40),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z765,Z4302,Z765,Z765⟩,⟨Z1528,(R Z5183 u120 120),Z1528,Z1528⟩,⟨Z2392,(R Z6676 u52 52),Z2392,Z2392⟩,⟨Z3265,(R Z7675 u24 24),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z964 91),Z4470,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R Z2616 u52 52),(R Z7134 u7 7),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3508⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3837,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1238,Z4662,Z1238,Z1238⟩,⟨(R u101 Z1997 101),(R Z6150 u7 7),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2936 121),(R Z7337 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4164,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1404 27),(R Z5098 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),(R Z6470 u24 24),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,(R (R (R Z7570 u24 24) u40 40) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4348,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1546,Z5221,Z1546,Z1546⟩,⟨(R u16 Z2439 16),(R Z7052 u7 7),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3281,(R Z7709 u40 40),Z3281,Z3281⟩⟩,⟨⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z4510,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,⟨Z1814,Z5506,Z1814,Z1814⟩,⟨Z2687,(R (R Z7163 u7 7) u52 52),Z2687,Z2687⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1025 68),Z4520,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1850,Z5584,Z1850,Z1850⟩,⟨(R Z2695 u120 120),(R (R Z7168 u7 7) u52 52),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R (R Z1252 u72 72) u120 120),Z4672,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2059 u72 72),(R Z6158 u7 7),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2941 121),(R Z7345 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z665,(R Z4176 u120 120),Z665,Z665⟩,⟨(R u91 Z1425 91),Z5105,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2275 108),(R Z6484 u24 24),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3174,(R (R Z7580 u40 40) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z790 16),Z4360,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1551,Z5283,Z1551,Z1551⟩,⟨Z2464,(R (R Z7064 u7 7) u52 52),Z2464,Z2464⟩,⟨Z3293,(R Z7727 u52 52),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1067 u5 5),Z4552,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u37 Z1876 37),Z5737,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2764,Z7212,Z2764,Z2764⟩⟩,⟨⟨Z484,Z3883,Z484,Z484⟩,⟨Z1331,Z4708,Z1331,Z1331⟩,⟨(R u108 Z2144 108),(R Z6220 u52 52),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),(R (R Z7489 u24 24) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4226,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨(R Z1495 u85 85),Z5136,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),Z6548,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3198,(R (R Z7627 u52 52) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R Z878 u85 85),Z4412,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1592 91),Z5389,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2548,(R (R Z7102 u7 7) u85 85),Z2548,Z2548⟩,⟨Z3327,Z7757,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4598,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1901 101),Z5841,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7243,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z522 27),Z4102,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1374 27),Z5011,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2193 u44 44),(R Z6386 u52 52),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7514 u40 40),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4268,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1512,(R Z5168 u120 120),Z1512,Z1512⟩,⟨Z2374,(R (R Z6613 u40 40) u52 52),Z2374,Z2374⟩,⟨Z3234,(R Z7650 u24 24),Z3234,Z3234⟩⟩,⟨⟨Z929,Z4448,Z929,Z929⟩,⟨(R Z1655 u80 80),(R Z5460 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2584,(R (R Z7120 u7 7) u40 40),Z2584,Z2584⟩,⟨Z3437,(R Z7811 u40 40),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3787,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1184,Z4638,Z1184,Z1184⟩,⟨(R Z1957 u70 70),(R (R Z6121 u7 7) u24 24),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z7280,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u68 Z593 68),Z4138,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1393 91),Z5086,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),(R Z6440 u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),(R Z7553 u52 52),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4316,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1535,(R Z5189 u120 120),Z1535,Z1535⟩,⟨Z2418,(R (R Z7040 u7 7) u85 85),Z2418,Z2418⟩,⟨Z3270,(R Z7685 u24 24),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z977 91),Z4486,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,Z5485,Z1760,Z1760⟩,⟨Z2630,(R (R Z7146 u7 7) u40 40),Z2630,Z2630⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u68 Z1029 68),Z4528,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1854 68),Z5597,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2699 u120 120),(R Z7175 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4680 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2063 u72 72) u120 120),(R Z6164 u7 7),(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨Z2946,Z7356,Z2946,Z2946⟩⟩,⟨⟨Z670,Z4184,Z670,Z670⟩,⟨(R u91 Z1429 91),Z5109,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2284 37),(R Z6502 u40 40),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3180,(R (R Z7593 u52 52) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4368,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u27 Z1559 27),Z5312,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2472 108),(R Z7084 u7 7),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3302,Z7736,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u6 Z1101 6),Z4564,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5750,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2774,(R (R Z7223 u52 52) u85 85),Z2774,Z2774⟩⟩,⟨⟨Z492,Z4060,Z492,Z492⟩,⟨Z1350,(R Z4718 u120 120),Z1350,Z1350⟩,⟨Z2150,Z6256,Z2150,Z2150⟩,⟨(R u121 Z2978 121),(R (R Z7497 u52 52) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4236,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1500,Z5150,Z1500,Z1500⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨Z3202,(R Z7631 u85 85),Z3202,Z3202⟩⟩,⟨⟨Z898,Z4420,Z898,Z898⟩,⟨Z1603,Z5432,Z1603,Z1603⟩,⟨(R Z2562 u52 52),(R (R Z7106 u7 7) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3339,Z7766,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3746,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4608 u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1910 37),(R Z5870 u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2824,Z7251,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z546 91),Z4110,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),(R Z5069 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2201 108),(R (R Z6401 u24 24) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7523 u40 40),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z727 16),Z4286,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1519,(R Z5174 u120 120),Z1519,Z1519⟩,⟨Z2379,(R Z6618 u40 40),Z2379,Z2379⟩,⟨Z3247,(R (R Z7661 u24 24) u40 40),Z3247,Z3247⟩⟩,⟨⟨Z933,(R Z4456 u120 120),Z933,Z933⟩,⟨Z1659,Z5464,Z1659,Z1659⟩,⟨Z2588,(R Z7125 u7 7),Z2588,Z2588⟩,⟨Z3446,(R Z7815 u40 40),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3817,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R Z1197 u85 85),Z4646,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),(R Z6132 u7 7),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2929 57),(R Z7316 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4146,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1397 27),Z5090,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),(R Z6454 u24 24),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3137 121),(R Z7561 u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4326,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1539,Z5193,Z1539,Z1539⟩,⟨Z2430,(R Z7044 u7 7),Z2430,Z2430⟩,⟨Z3274,(R Z7693 u52 52),Z3274,Z3274⟩⟩,⟨⟨Z985,Z4496,Z985,Z985⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨Z2644,(R (R Z7150 u7 7) u40 40),Z2644,Z2644⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1033,Z4536,Z1033,Z1033⟩,⟨(R u108 Z1858 108),Z5678,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u37 Z2714 37),Z7182,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4688,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6186 u24 24),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),(R Z7371 u40 40),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4196,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1455,Z5113,Z1455,Z1455⟩,⟨(R u37 Z2291 37),Z6512,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3187,(R (R Z7607 u40 40) u85 85),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z800 16),Z4392,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u27 Z1566 27),Z5324,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u80 80),(R Z7090 u7 7),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3311 u120 120),(R Z7742 u40 40),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3666,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1105 6),Z4582,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u101 Z1892 101),Z5805,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2784,(R (R Z7230 u24 24) u40 40),Z2784,Z2784⟩⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,⟨Z1355,Z4726,Z1355,Z1355⟩,⟨(R u108 Z2157 108),(R Z6350 u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2982 121),(R Z7502 u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4244,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1504,Z5156,Z1504,Z1504⟩,⟨Z2351,(R Z6572 u40 40),Z2351,Z2351⟩,⟨Z3206,(R Z7637 u24 24),Z3206,Z3206⟩⟩,⟨⟨Z908,Z4430,Z908,Z908⟩,⟨Z1634,Z5444,Z1634,Z1634⟩,⟨Z2571,(R (R (R Z7110 u7 7) u24 24) u40 40),Z2571,Z2571⟩,⟨Z3376,(R Z7774 u40 40),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1163,Z4616,Z1163,Z1163⟩,⟨(R u37 (R u6 Z1914 6) 37),(R Z5922 u40 40),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R Z2853 u120 120),Z7263,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4118,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z5074,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),(R Z6410 u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3092 108),Z7529,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z761,Z4296,Z761,Z761⟩,⟨Z1525,Z5180,Z1525,Z1525⟩,⟨Z2385,(R Z6624 u40 40),Z2385,Z2385⟩,⟨Z3262,(R (R Z7665 u24 24) u40 40),Z3262,Z3262⟩⟩,⟨⟨(R u27 Z941 27),Z4464,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5471,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2592,(R Z7131 u7 7),Z2592,Z2592⟩,⟨Z3491,(R Z7845 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3829,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1228,Z4656,Z1228,Z1228⟩,⟨(R u101 Z1988 101),(R (R Z6140 u7 7) u40 40),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2933 121),(R Z7329 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4156,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1401 27),Z5095,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),(R (R Z6463 u24 24) u40 40),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),Z7566,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4342,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1543,Z5215,Z1543,Z1543⟩,⟨Z2434,(R (R Z7049 u7 7) u52 52),Z2434,Z2434⟩,⟨Z3278,(R Z7706 u40 40),Z3278,Z3278⟩⟩,⟨⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z4504,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,⟨Z1811,(R Z5503 u120 120),Z1811,Z1811⟩,⟨Z2677,(R Z7160 u7 7),Z2677,Z2677⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z4544,Z1044,Z1044⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5707,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u101 Z2734 101),Z7205,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨Z1321,Z4698,Z1321,Z1321⟩,⟨(R Z2138 u44 44),(R Z6201 u40 40),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7384 u52 52),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z678,Z4210,Z678,Z678⟩,⟨Z1470,Z5131,Z1470,Z1470⟩,⟨(R u101 Z2307 101),Z6528,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,(R (R Z7611 u40 40) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z849 1),Z4402,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1585 91),Z5354,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),(R (R Z7096 u7 7) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3315 u120 120),(R Z7746 u40 40),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1132,Z4590,Z1132,Z1132⟩,⟨(R u101 Z1896 101),(R Z5813 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2802 u120 120),Z7238,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z507,Z4090,Z507,Z507⟩,⟨(R u27 Z1362 27),Z4953,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2162,Z6366,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7509 u24 24),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z716,Z4252,Z716,Z716⟩,⟨Z1508,Z5162,Z1508,Z1508⟩,⟨Z2355,(R Z6608 u40 40),Z2355,Z2355⟩,⟨Z3210,(R (R Z7644 u24 24) u40 40),Z3210,Z3210⟩⟩,⟨⟨Z920,Z4440,Z920,Z920⟩,⟨Z1647,Z5451,Z1647,Z1647⟩,⟨Z2578,(R (R Z7115 u7 7) u24 24),Z2578,Z2578⟩,⟨Z3417,(R Z7807 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3776,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1180,Z4626,Z1180,Z1180⟩,⟨(R u101 Z1934 101),(R Z6113 u7 7),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2857 u120 120),(R Z7269 u40 40),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,⟨(R u91 Z1389 91),Z5081,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),(R (R Z6420 u40 40) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3100,(R (R Z7542 u40 40) u52 52),Z3100,Z3100⟩⟩,⟨⟨Z766,Z4304,Z766,Z766⟩,⟨Z1529,Z5184,Z1529,Z1529⟩,⟨Z2401,(R Z6690 u52 52),Z2401,Z2401⟩,⟨Z3266,(R Z7677 u24 24),Z3266,Z3266⟩⟩,⟨⟨(R u91 Z967 91),Z4472,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,Z5478,Z1726,Z1726⟩,⟨Z2621,(R Z7135 u7 7),Z2621,Z2621⟩,Z3509⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3841,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1248 u72 72),Z4664,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1998 101),(R Z6152 u7 7),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2937 121),(R Z7338 u24 24),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z647,Z4166,Z647,Z647⟩,⟨(R u91 Z1421 91),Z5099,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),(R Z6472 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,(R (R Z7572 u24 24) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4352,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1547,Z5233,Z1547,Z1547⟩,⟨(R u16 Z2445 16),(R (R Z7055 u7 7) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3282,(R Z7710 u40 40),Z3282,Z3282⟩⟩,⟨⟨Z1016,Z4512,Z1016,Z1016⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨Z2688,(R Z7164 u7 7),Z2688,Z2688⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z4522,Z1026,Z1026⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2696 u120 120),(R (R Z7169 u7 7) u52 52),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4674,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2060 u72 72) u120 120),(R Z6160 u7 7),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R u121 Z2942 121),Z7347,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z666,Z4178,Z666,Z666⟩,⟨(R u91 Z1426 91),Z5106,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,(R Z6488 u24 24),Z2276,Z2276⟩,⟨Z3176,(R (R Z7584 u52 52) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4362,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1552,Z5297,Z1552,Z1552⟩,⟨(R u108 Z2466 108),(R Z7067 u7 7),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3294,(R Z7729 u52 52),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1068 u5 5),Z4554,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u37 Z1882 37),(R Z5747 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2766,(R Z7216 u85 85),Z2766,Z2766⟩⟩,⟨⟨Z485,Z3884,Z485,Z485⟩,⟨Z1344,(R Z4710 u120 120),Z1344,Z1344⟩,⟨(R u108 Z2145 108),(R Z6241 u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2975 121),(R Z7490 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4228,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1496,Z5137,Z1496,Z1496⟩,⟨(R u101 Z2322 101),(R Z6554 u52 52),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3199,(R (R Z7628 u52 52) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z883,Z4414,Z883,Z883⟩,⟨(R u91 Z1596 91),Z5401,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2551,(R (R (R Z7103 u7 7) u52 52) u85 85),Z2551,Z2551⟩,⟨Z3331,(R Z7759 u52 52),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u85 85),Z4602,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1902 101),Z5866,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2811,(R Z7244 u52 52),Z2811,Z2811⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z5059,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2194 u44 44),(R Z6388 u52 52),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3052,(R Z7518 u52 52),Z3052,Z3052⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4270,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1513,Z5170,Z1513,Z1513⟩,⟨Z2376,(R (R Z6614 u40 40) u52 52),Z2376,Z2376⟩,⟨Z3239,(R Z7651 u24 24),Z3239,Z3239⟩⟩,⟨⟨Z930,Z4450,Z930,Z930⟩,⟨(R Z1656 u80 80),Z5461,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2585,(R Z7122 u7 7),Z2585,Z2585⟩,⟨Z3441,(R (R Z7812 u40 40) u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3810,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1193,Z4640,Z1193,Z1193⟩,⟨Z1958,(R (R Z6122 u7 7) u24 24),Z1958,Z1958⟩,⟨(R u57 Z2915 57),(R Z7287 u52 52),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4140,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨(R u108 Z2259 108),(R Z6444 u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3124 57),Z7554,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4318,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1536,Z5190,Z1536,Z1536⟩,⟨Z2424,(R (R Z7041 u7 7) u24 24),Z2424,Z2424⟩,⟨Z3271,(R Z7686 u24 24),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z979 91),Z4488,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,Z5487,Z1761,Z1761⟩,⟨Z2639,(R (R Z7147 u7 7) u40 40),Z2639,Z2639⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z4530,Z1030,Z1030⟩,⟨(R u108 Z1855 108),Z5607,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2700,Z7177,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4682,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2064,(R Z6166 u7 7),Z2064,Z2064⟩,⟨(R u57 Z2947 57),Z7357,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4186,Z671,Z671⟩,⟨(R u91 Z1430 91),Z5110,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),(R Z6504 u40 40),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3181,(R Z7594 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4372,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u27 Z1560 27),Z5315,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2473 108),(R Z7085 u7 7),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3303,(R Z7737 u52 52),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z1102,(R Z4574 u120 120),Z1102,Z1102⟩,⟨(R u101 Z1889 101),Z5751,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2776,(R Z7224 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,⟨Z1351,(R Z4720 u120 120),Z1351,Z1351⟩,⟨(R u108 Z2154 108),(R Z6261 u40 40),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2979 121),(R Z7499 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u6 Z688 6),(R Z4238 u120 120),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1501,(R Z5153 u120 120),Z1501,Z1501⟩,⟨Z2345,Z6562,Z2345,Z2345⟩,⟨Z3203,(R Z7632 u85 85),Z3203,Z3203⟩⟩,⟨⟨Z901,Z4424,Z901,Z901⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R Z2563 u52 52),(R (R Z7107 u7 7) u24 24),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3341,(R Z7771 u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3747,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1147 u70 70),Z4610,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1911 37),(R Z5871 u120 120),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2827,(R Z7253 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z548 91),Z4112,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z5071,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2203 108),(R (R Z6402 u24 24) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7525,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z728 16),Z4288,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1520,Z5176,Z1520,Z1520⟩,⟨Z2380,(R Z6620 u40 40),Z2380,Z2380⟩,⟨Z3258,(R (R Z7662 u24 24) u40 40),Z3258,Z3258⟩⟩,⟨⟨Z934,Z4458,Z934,Z934⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5466,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2589,(R Z7127 u7 7),Z2589,Z2589⟩,⟨Z3447,(R Z7837 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3823,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R Z1198 u85 85),Z4650,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1985 101),(R (R Z6137 u7 7) u40 40),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2930 121),Z7317,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4148,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1398 27),Z5091,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),(R Z6456 u24 24),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),(R Z7562 u52 52),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4328,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1540,Z5209,Z1540,Z1540⟩,⟨Z2431,(R (R Z7045 u7 7) u40 40),Z2431,Z2431⟩,⟨Z3275,Z7694,Z3275,Z3275⟩⟩,⟨⟨Z989,(R Z4498 u120 120),Z989,Z989⟩,⟨Z1773,(R Z5495 u120 120),Z1773,Z1773⟩,⟨Z2646,(R (R Z7151 u7 7) u40 40),Z2646,Z2646⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1034 68),(R Z4538 u120 120),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5700,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u37 Z2716 37),(R Z7184 u52 52),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4690,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,(R Z6188 u24 24),Z2112,Z2112⟩,⟨(R u57 Z2951 57),(R (R Z7373 u40 40) u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4198,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1461,Z5114,Z1461,Z1461⟩,⟨(R u37 Z2294 37),(R Z6517 u52 52),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3188,(R (R (R Z7608 u40 40) u52 52) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨(R u27 Z1571 27),Z5325,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2488,(R (R Z7091 u7 7) u52 52),Z2488,Z2488⟩,⟨(R Z3312 u120 120),(R Z7743 u40 40),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u6 Z1112 6),Z4584,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1893 101),Z5808,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2797,(R Z7232 u24 24),Z2797,Z2797⟩⟩,⟨⟨Z501,Z4080,Z501,Z501⟩,⟨Z1356,Z4728,Z1356,Z1356⟩,⟨(R u108 Z2158 108),(R Z6352 u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7504 u24 24) u40 40),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z703,Z4246,Z703,Z703⟩,⟨Z1505,Z5158,Z1505,Z1505⟩,⟨Z2352,Z6596,Z2352,Z2352⟩,⟨Z3207,(R Z7638 u24 24),Z3207,Z3207⟩⟩,⟨⟨Z911,Z4434,Z911,Z911⟩,⟨Z1636,Z5445,Z1636,Z1636⟩,⟨Z2573,(R (R Z7112 u7 7) u24 24),Z2573,Z2573⟩,⟨Z3378,(R (R Z7804 u40 40) u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1169 u7 7) u24 24),Z4618,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z6102 u7 7),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨(R Z2854 u120 120),(R Z7266 u40 40),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4120,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5076,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),(R Z6414 u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3094 108),(R Z7535 u52 52),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z763,(R Z4298 u120 120),Z763,Z763⟩,⟨Z1526,Z5181,Z1526,Z1526⟩,⟨Z2388,Z6662,Z2388,Z2388⟩,⟨Z3263,(R (R Z7666 u24 24) u40 40),Z3263,Z3263⟩⟩,⟨⟨(R u27 Z945 27),Z4466,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5473,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2593,(R Z7132 u7 7),Z2593,Z2593⟩,⟨Z3493,(R Z7849 u52 52),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3830,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1229,(R Z4658 u120 120),Z1229,Z1229⟩,⟨(R u101 Z1995 101),(R Z6146 u7 7),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),(R Z7333 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4158,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1402 27),Z5096,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),(R (R Z6464 u24 24) u40 40),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3149 121),(R (R Z7567 u24 24) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4344,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1544,Z5216,Z1544,Z1544⟩,⟨Z2435,(R Z7050 u7 7),Z2435,Z2435⟩,⟨Z3279,(R Z7707 u40 40),Z3279,Z3279⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4506,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1812,(R Z5504 u120 120),Z1812,Z1812⟩,⟨Z2682,(R Z7161 u7 7),Z2682,Z2682⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1063 u5 5),Z4546,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u68 Z1863 68),Z5711,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R Z7207 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,⟨Z1324,Z4700,Z1324,Z1324⟩,⟨(R Z2140 u44 44),(R Z6202 u40 40),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2955 57),Z7385,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4212,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1477,Z5132,Z1477,Z1477⟩,⟨(R u101 Z2310 101),(R Z6538 u40 40),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3195,(R (R Z7619 u52 52) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z859 65),Z4404,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5361,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R (R Z7097 u7 7) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3316 u120 120),(R Z7747 u40 40),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1134,Z4592,Z1134,Z1134⟩,⟨(R u101 Z1897 101),Z5814,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2803 u120 120),Z7239,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,⟨(R u27 Z1364 27),Z4960,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2168,(R Z6369 u40 40),Z2168,Z2168⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7510 u24 24),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4256,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1509,Z5163,Z1509,Z1509⟩,⟨Z2367,(R Z6609 u40 40),Z2367,Z2367⟩,⟨Z3211,(R Z7646 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z922,Z4442,Z922,Z922⟩,⟨Z1650,Z5452,Z1650,Z1650⟩,⟨Z2579,(R (R Z7116 u7 7) u24 24),Z2579,Z2579⟩,⟨Z3420,(R (R Z7808 u40 40) u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3780,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1181,Z4628,Z1181,Z1181⟩,⟨(R u101 Z1936 101),(R Z6116 u7 7),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2861,(R Z7270 u40 40),Z2861,Z2861⟩⟩,⟨⟨(R u16 Z566 16),Z4132,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1390 91),Z5083,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),(R Z6425 u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,(R Z7543 u40 40),Z3105,Z3105⟩⟩,⟨⟨Z768,Z4306,Z768,Z768⟩,⟨Z1530,Z5185,Z1530,Z1530⟩,⟨Z2404,(R Z6693 u52 52),Z2404,Z2404⟩,⟨Z3267,(R Z7681 u24 24),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z970 91),Z4476,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1734,Z5479,Z1734,Z1734⟩,⟨Z2623,(R Z7136 u7 7),Z2623,Z2623⟩,Z3510⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3854,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1249 u120 120),Z4666,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1999 101),(R (R Z6153 u7 7) u52 52),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2938 121),(R (R Z7339 u24 24) u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z648,Z4168,Z648,Z648⟩,⟨(R u91 Z1422 91),Z5100,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2272 108),(R (R Z6477 u24 24) u52 52),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3161,(R (R (R Z7574 u24 24) u52 52) u85 85),Z3161,Z3161⟩⟩,⟨⟨(R u16 Z787 16),(R Z4354 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1548,Z5257,Z1548,Z1548⟩,⟨(R u16 Z2451 16),(R (R Z7056 u7 7) u24 24),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3283,(R Z7711 u40 40),Z3283,Z3283⟩⟩,⟨⟨(R u68 Z1018 68),Z4514,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨Z2689,(R Z7165 u7 7),Z2689,Z2689⟩,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31122 ok31122)
