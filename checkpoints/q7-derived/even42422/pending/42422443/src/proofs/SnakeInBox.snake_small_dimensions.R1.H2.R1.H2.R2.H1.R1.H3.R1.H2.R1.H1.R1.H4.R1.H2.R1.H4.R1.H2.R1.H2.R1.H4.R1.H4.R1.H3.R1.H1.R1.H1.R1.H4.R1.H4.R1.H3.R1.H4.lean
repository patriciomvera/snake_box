import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s26667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 990868890009886732) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 990882084149575716) (lf 22542605918217) (lf 22542605918217)) (lf 14698586323) (lf 3350935)) (node (node (lf 1206980094170578948) (lf 6493974564656153624584) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 106114751766673) (lf 8265136760400524181660) (lf 3375481)) (node (node (lf 1261038684137005078) (lf 7231862344203410636812) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 68723839311925) (lf 13429734148749317144620) (lf 1135014320561684532)) (node (node (lf 1302559) (lf 936833390257684506) (lf 1302559) (lf 1302559)) (lf 8412670170696942895236) (lf 1139544861982818492) (lf 711654510547943452))) (node (node (node (lf 1335443) (lf 936845484885434416) (lf 1335443) (lf 1335443)) (node (lf 12483657890) (lf 8117450194722365145136) (lf 12483657890) (lf 12483657890)) (lf 1745093) (lf 3162443)) (node (node (lf 1294470) (lf 6936768480020026228744) (lf 1294470) (lf 1294470)) (lf 11363716799950966136882) (lf 53332690051153) (lf 125357412974692)) (node (node (lf 10805780617) (lf 8117414146134136815628) (lf 10805780617) (lf 10805780617)) (lf 103916399599773) (lf 679987) (lf 109964249989192)) (node (node (lf 53330676293657) (lf 8707601881097975398432) (lf 53330676293657) (lf 53330676293657)) (lf 13490495625) (lf 3326217) (lf 864776898415689756))) (node (node (node (lf 11074117765) (lf 129749620408371) (lf 11074117765) (lf 11074117765)) (node (lf 15906250925) (lf 882808887366418492) (lf 15906250925) (lf 15906250925)) (lf 123159665344712) (lf 3539287)) (node (node (lf 1204243) (lf 882780300064096264) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 15101206689) (lf 1135014318951071772)) (node (node (lf 1286173) (lf 8707854071681992327180) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 16980549813) (lf 774704907478728732)) (node (node (lf 8264866511433774596240) (lf 8117450185926272122912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14027432133) (lf 3244315) (lf 810742498443296812))) (node (node (node (lf 9740205143286557491204) (lf 630578719320277000) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 166030416937007) (lf 8117504248913009967172) (lf 166030416937007) (lf 166030416937007)) (lf 120960977617050) (lf 3178861)) (node (node (lf 954862087519273092) (lf 7231817308207136849932) (lf 954862087519273092) (lf 954862087519273092)) (lf 12416524441) (lf 1876169) (lf 1135014320024813612)) (node (node (lf 12684861595) (lf 8707601877799440515098) (lf 12684861595) (lf 12684861595)) (lf 1597507) (lf 68727329366077) (lf 105562780860480)) (node (node (lf 88255274414891845003001860) (lf 7674638258362913259556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 62128917192777) (lf 3359023) (lf 806221308240166920)))) (node (node (node (node (lf 548869) (lf 84667093377050) (lf 548869) (lf 548869)) (node (lf 10920724719606218145828) (lf 936838888755429412) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 51132995625029) (lf 3547567)) (node (node (lf 95117487743109) (lf 7674566185375712411656) (lf 95117487743109) (lf 95117487743109)) (lf 105564995944592) (lf 9298167940976408625308) (lf 3473785)) (node (node (lf 10805780631) (lf 738667311011233804) (lf 10805780631) (lf 10805780631)) (lf 68723570810909) (lf 138554371768524) (lf 1026927929907249210)) (node (node (lf 52231030448159) (lf 8117504225823265783834) (lf 52231030448159) (lf 52231030448159)) (lf 12027628456416746422278) (lf 16913268928) (lf 9297915703657241051164))) (node (node (node (lf 1089541) (lf 882808893070671932) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 990888681219342384) (lf 26941055082509) (lf 26941055082509)) (lf 16443482325) (lf 3178833)) (node (node (lf 14026940557) (lf 8117360100739585015816) (lf 14026940557) (lf 14026940557)) (lf 12416622757) (lf 1585320401457348688) (lf 107212585173016)) (node (node (lf 85231410240267290920763402) (lf 7674728317161321299980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 106115557138589) (lf 16376283314) (lf 116561319755860)) (node (node (lf 10625756967207516209176) (lf 7674638256163890004000) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 14027399305) (lf 3260685) (lf 9298059818845317169180))) (node (node (node (lf 13221798021) (lf 114361222545488) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 103360401817660) (lf 12684992653) (lf 12684992653)) (lf 123159665246360) (lf 3277149)) (node (node (lf 1237139) (lf 74773099495432) (lf 1237139) (lf 1237139)) (lf 8120639541) (lf 64328745918533) (lf 107212987826206)) (node (node (lf 33537051025421) (lf 6936696432321592819738) (lf 33537051025421) (lf 33537051025421)) (lf 11806208975238779502624) (lf 1135041811574325428) (lf 774711504548495400)) (node (node (lf 1335331) (lf 990879885126320160) (lf 1335331) (lf 1335331)) (lf 14832738501) (lf 3359007) (lf 1008900882047959084))) (node (node (node (lf 84122371432583) (lf 8707493781512778776584) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622121) (lf 8707854102468317904964) (lf 35737416622121) (lf 35737416622121)) (lf 53332555767837) (lf 3309933)) (node (node (lf 5838659603) (lf 8707556834106585333772) (lf 5838659603) (lf 5838659603)) (lf 11585104751533025091634) (lf 15302459560) (lf 125357412614190)) (node (node (lf 121508719730843) (lf 7674638252865355120666) (lf 121508719730843) (lf 121508719730843)) (lf 811075) (lf 14020088513050138345532) (lf 125353990160484)) (node (node (lf 125906229469349) (lf 7231970443788607258660) (lf 125906229469349) (lf 125906229469349)) (lf 1513271053890756686) (lf 3391797) (lf 882803942382665736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 806241101328810020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749833) (lf 7231970450385677025328) (lf 11342749833) (lf 11342749833)) (lf 14295916741) (lf 3260741)) (node (node (lf 918820095555379332) (lf 6493992579054663139336) (lf 918820095555379332) (lf 918820095555379332)) (lf 417827) (lf 53332689936415) (lf 3219847)) (node (node (lf 10268893321) (lf 792710504929165324) (lf 10268893321) (lf 10268893321)) (lf 95509714816837451367415836) (lf 1135037413527748780) (lf 1026927930309902400)) (node (node (lf 10805829783) (lf 1062934181703303194) (lf 10805829783) (lf 10805829783)) (lf 44535120453701) (lf 3326211) (lf 8264916049926136627228))) (node (node (node (lf 2483134469) (lf 103366106267708) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 936845485825196080) (lf 59926672416781) (lf 59926672416781)) (lf 14430134423) (lf 3293521)) (node (node (lf 11879587985) (lf 846751501434454024) (lf 11879587985) (lf 11879587985)) (lf 9002857885867424759972) (lf 1843421) (lf 878304192388087836)) (node (node (lf 85232590957989897410068490) (lf 936825693676290060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 139100905971885) (lf 8121131061) (lf 123158389522528)) (node (node (lf 123705863954585) (lf 7231970441589584003104) (lf 123705863954585) (lf 123705863954585)) (lf 876623) (lf 3391763) (lf 7379472335485979164702))) (node (node (node (lf 4765048839) (lf 1062963869255565392) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511117) (lf 8707800054874742849596) (lf 103915728511117) (lf 103915728511117)) (lf 6241869851) (lf 3211615)) (node (node (lf 14295670937) (lf 8707800026287440527368) (lf 14295670937) (lf 14295670937)) (lf 3825541145) (lf 15906676933) (lf 107213658914856)) (node (node (lf 51129505521677) (lf 8117288053041151606810) (lf 51129505521677) (lf 51129505521677)) (lf 12953559225) (lf 1693419988264583224) (lf 94567664042028)) (node (node (lf 55528088969251) (lf 936836689732173856) (lf 55528088969251) (lf 55528088969251)) (lf 14832738445) (lf 3277089) (lf 1008911877164236864))) (node (node (node (lf 7379382255801213173892) (lf 6936669400828223897608) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695672361) (lf 1062963868517138502) (lf 62125695672361) (lf 62125695672361)) (lf 12839366271999406669852) (lf 3457393)) (node (node (lf 14429659287) (lf 7231844329804901122060) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 62129722712165) (lf 878304193998700596)) (node (node (lf 103914654638221) (lf 7674692296060883664922) (lf 103914654638221) (lf 103914654638221)) (lf 55531042054213) (lf 16980549821) (lf 7379472332187444281368)) (node (node (lf 8412526040113757855906) (lf 846766896207855652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1008921229187940496) (lf 3522871) (lf 990890333439754248)))) (node (node (node (node (lf 1597573) (lf 936847139790258212) (lf 1597573) (lf 1597573)) (node (lf 828759099802157192) (lf 846773493277622320) (lf 828759099802157192) (lf 828759099802157192)) (lf 14832804037) (lf 3211591)) (node (node (lf 10604380294) (lf 7674584199774221926408) (lf 10604380294) (lf 10604380294)) (lf 1466531) (lf 12913153249393756454942) (lf 138551552344075)) (node (node (lf 12416393353) (lf 8707655913298387664908) (lf 12416393353) (lf 12416393353)) (lf 106115557187741) (lf 202317723467824) (lf 954873085252239432)) (node (node (lf 35736342749209) (lf 738678304516898848) (lf 35736342749209) (lf 35736342749209)) (lf 14027399365) (lf 3178761) (lf 8264952078723155656732))) (node (node (node (lf 1122437) (lf 114361222430790) (lf 1122437) (lf 1122437)) (node (lf 59927477723149) (lf 1062946276331208752) (lf 59927477723149) (lf 59927477723149)) (lf 15101239497) (lf 3490133)) (node (node (lf 114909770817677) (lf 8707709954294892953608) (lf 114909770817677) (lf 114909770817677)) (lf 1515699) (lf 15101304993) (lf 1008913529384468508)) (node (node (lf 102815008776339) (lf 8117504218126684389388) (lf 102815008776339) (lf 102815008776339)) (lf 4362592303) (lf 7852564565) (lf 13087211632)) (node (node (lf 106113677893777) (lf 846764697184600096) (lf 106113677893777) (lf 106113677893777)) (lf 1679555) (lf 3490073) (lf 9297933724652820332584))) (node (node (node (lf 1122313) (lf 6051162634893771505672) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 936856480001867844) (lf 130304812884133) (lf 130304812884133)) (lf 8255135771) (lf 3440993)) (node (node (lf 954848893111255172) (lf 5903651734897633214476) (lf 954848893111255172) (lf 954848893111255172)) (lf 12416622761) (lf 15369543845) (lf 900827139401121836)) (node (node (lf 88521223397517) (lf 7231862351899992031258) (lf 88521223397517) (lf 88521223397517)) (lf 12953526449) (lf 2072701) (lf 94567664582700)) (node (node (lf 55528894308389) (lf 1062937480238186528) (lf 55528894308389) (lf 55528894308389)) (lf 6376005711) (lf 3227941) (lf 1008916275210747976))) (node (node (node (lf 7379454317793767399556) (lf 8117261021547782684680) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11216124835161333678124) (lf 990906273539784784) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 123709890977949) (lf 3424627)) (node (node (lf 14429642887) (lf 720652912501719052) (lf 14429642887) (lf 14429642887)) (lf 68723570860077) (lf 68726792478765) (lf 1008913530995081268)) (node (node (lf 14832345229) (lf 882790194058133530) (lf 14832345229) (lf 14832345229)) (lf 11953940565910645915652) (lf 139104664527069) (lf 6346391615862070296604)) (node (node (lf 8412526040113757855876) (lf 8117450188125295378468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1728595) (lf 3195197) (lf 806241099718197260))))) (node (node (node (node (node (lf 90117) (lf 990868891822161932) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 90166262284324) (lf 26940786647049) (lf 26940786647049)) (lf 14430134419) (lf 3408193)) (node (node (lf 1206988890263601156) (lf 6936696422425988169736) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 106114751733905) (lf 9298167940976811344028) (lf 3408249)) (node (node (lf 1261038683667218440) (lf 738667309400621068) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 68723839311917) (lf 13429788193594314407980) (lf 878307492936286266)) (node (node (lf 34636831121435) (lf 990876586591436826) (lf 34636831121435) (lf 34636831121435)) (lf 8412670172895966150788) (lf 2072801) (lf 9297870667660967264284))) (node (node (node (lf 1597587) (lf 936847140595564592) (lf 1597587) (lf 1597587)) (node (lf 1523874) (lf 882802290296651824) (lf 1523874) (lf 1523874)) (lf 2007253) (lf 3195211)) (node (node (lf 9731940489) (lf 7231916385199915925512) (lf 9731940489) (lf 9731940489)) (lf 11363716797751741530148) (lf 53332690051105) (lf 878300893584719896)) (node (node (lf 12416393353) (lf 846753702068322316) (lf 12416393353) (lf 12416393353)) (lf 139100906021037) (lf 111830139851395718072385586) (lf 1135017070347386952)) (node (node (lf 10625612834976808796184) (lf 6936768493214165762080) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 13490495625) (lf 3178765) (lf 9298023790048298139676))) (node (node (node (lf 13221601413) (lf 129754385449030) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 8707746011679214305340) (lf 12684992677) (lf 12684992677)) (lf 1008923978503880856) (lf 3178845)) (node (node (lf 1812127763) (lf 8707745983091911983112) (lf 1812127763) (lf 1812127763)) (lf 4362543157) (lf 1876069) (lf 900827138461597726)) (node (node (lf 18143888236557) (lf 1062926485121908748) (lf 18143888236557) (lf 18143888236557)) (lf 35738356162593) (lf 16443547861) (lf 85771571019804)) (node (node (lf 8265006124671624773784) (lf 882793494203629600) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14832771277) (lf 3277083) (lf 7379562415175108132908))) (node (node (node (lf 9740205152082650513412) (lf 7674476113383164837896) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 166030416928806) (lf 936856480941473860) (lf 166030416928806) (lf 166030416928806)) (lf 1810525) (lf 3195245)) (node (node (lf 1677910035) (lf 693631313126834188) (lf 1677910035) (lf 1677910035)) (lf 864792845361676440) (lf 1876137) (lf 107214463729710)) (node (node (lf 14832345243) (lf 6936768489915630878746) (lf 14832345243) (lf 14832345243)) (lf 565315) (lf 68726792364093) (lf 1026930675867746376)) (node (node (lf 88255274414894044026257412) (lf 8117360116132747804708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12396716473473078771784) (lf 3440943) (lf 806229004821676040)))) (node (node (node (node (lf 155655) (lf 936847139119169562) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 8707800041680603316260) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 64327672045637) (lf 3178821)) (node (node (lf 95118293082253) (lf 8117288043145546956808) (lf 95118293082253) (lf 95118293082253)) (lf 105564995911824) (lf 53332690034775) (lf 3506553)) (node (node (lf 10268893321) (lf 8707601870102859120652) (lf 10268893321) (lf 10268893321)) (lf 95507501207548606221221916) (lf 138554371768492) (lf 107214866939962)) (node (node (lf 10551816850933027127318) (lf 936833391197290522) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12027664485213765386246) (lf 3162371) (lf 774704900902060060))) (node (node (node (lf 872488965) (lf 936852081955274803) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 96763332050992) (lf 59926672416805) (lf 59926672416805)) (lf 1761367) (lf 3211601)) (node (node (lf 10805715081) (lf 792708307516522504) (lf 10805715081) (lf 10805715081)) (lf 134702591025317) (lf 1585320401457250336) (lf 107212585238552)) (node (node (lf 85232590831888008332066826) (lf 8117450174931155845132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 139101174472885) (lf 8389599349) (lf 1135024766928781398)) (node (node (lf 88521357631633) (lf 8117360113933724549152) (lf 88521357631633) (lf 88521357631633)) (lf 1646729) (lf 3293453) (lf 1008892085954936860))) (node (node (node (lf 1105927) (lf 114357196013648) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 1062952873400778812) (lf 15906349229) (lf 15906349229)) (lf 123159531028632) (lf 3293533)) (node (node (lf 1269907) (lf 1062924286098456584) (lf 1269907) (lf 1269907)) (lf 4362543145) (lf 59930162274341) (lf 878300894658461736)) (node (node (lf 51129237069837) (lf 7231844337501482516506) (lf 51129237069837) (lf 51129237069837)) (lf 11806208975238511067168) (lf 991351) (lf 92368640786472)) (node (node (lf 6644080675) (lf 87967239028768) (lf 6644080675) (lf 6644080675)) (lf 15906480325) (lf 3178785) (lf 94566053969964))) (node (node (node (lf 92918464454789) (lf 5903651732698609958920) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688745) (lf 1062957271447486532) (lf 62125695688745) (lf 62125695688745)) (lf 68725987057693) (lf 3342701)) (node (node (lf 5838725143) (lf 6051252709085342334988) (lf 5838725143) (lf 5838725143)) (lf 94905178124558541550665754) (lf 8255283307) (lf 13087146030)) (node (node (lf 10805813389) (lf 8117360110635189665818) (lf 10805813389) (lf 10805813389)) (lf 1614019) (lf 14020088509751603462204) (lf 9664659568)) (node (node (lf 125905424130181) (lf 846766894597242916) (lf 125905424130181) (lf 125905424130181)) (lf 1513271053890756680) (lf 3424565) (lf 98415418064904)))) (node (node (node (node (lf 1106053) (lf 882803944261713956) (lf 1106053) (lf 1106053)) (node (lf 12416589993) (lf 846773491667009584) (lf 12416589993) (lf 12416589993)) (lf 1745107) (lf 3293509)) (node (node (lf 918828891648401540) (lf 6936714436824497684488) (lf 918828891648401540) (lf 918828891648401540)) (lf 417811) (lf 52232909938719) (lf 3391869)) (node (node (lf 10805780617) (lf 7674638245168773726220) (lf 10805780617) (lf 10805780617)) (lf 95509714830349899516968988) (lf 62129722499121) (lf 107215269527616)) (node (node (lf 10671579287) (lf 6493992592248802672672) (lf 10671579287) (lf 10671579287)) (lf 40136939708425) (lf 3514795) (lf 774704905331245084))) (node (node (node (lf 4630618117) (lf 1062952878165819452) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 8707800048277673082928) (lf 33538124849165) (lf 33538124849165)) (lf 14430126230) (lf 3342673)) (node (node (lf 14027071633) (lf 7674692286165279014920) (lf 14027071633) (lf 14027071633)) (lf 516153) (lf 15101304993) (lf 878307490923020316)) (node (node (lf 102815008792731) (lf 990868890010042380) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401697964) (lf 8389566565) (lf 125357412712548)) (node (node (lf 106113677910161) (lf 846764695573987360) (lf 106113677910161) (lf 106113677910161)) (lf 647179) (lf 3375385) (lf 774706004842872862))) (node (node (node (lf 1122439) (lf 129754385449054) (lf 1122439) (lf 1122439)) (node (lf 130304812916909) (lf 990895278423507004) (lf 130304812916909) (lf 130304812916909)) (lf 8255168603) (lf 3277151)) (node (node (lf 12147990661) (lf 990866691121184776) (lf 12147990661) (lf 12147990661)) (lf 8120639529) (lf 15906676901) (lf 1135014319756378152)) (node (node (lf 51131384602653) (lf 720660609083113498) (lf 51131384602653) (lf 51131384602653)) (lf 12953559217) (lf 206716307161144) (lf 864785696119324716)) (node (node (lf 55528357404707) (lf 8707800039481580060704) (lf 55528357404707) (lf 55528357404707)) (lf 15906480269) (lf 3293473) (lf 1135012667536048192))) (node (node (node (lf 7379454313395251101828) (lf 7231817306008113594376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446957) (lf 120952588042310) (lf 62126769446957) (lf 62126769446957)) (lf 12839492374438441861148) (lf 3482023)) (node (node (lf 10671546515) (lf 720652910891106316) (lf 10671546515) (lf 10671546515)) (lf 35738222026805) (lf 68727060930667) (lf 878307492533633076)) (node (node (lf 121506840682637) (lf 8117414153830718210074) (lf 121506840682637) (lf 121506840682637)) (lf 11953940565910847266882) (lf 16980484317) (lf 774702706307989528)) (node (node (lf 8412490009117514285188) (lf 8707709969688055742500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912656949392) (lf 3359035) (lf 98415418261512)))) (node (node (node (node (lf 1204359) (lf 936838890433151012) (lf 1204359) (lf 1204359)) (node (lf 12483657890) (lf 8707709976285125509168) (lf 12483657890) (lf 12483657890)) (lf 16443482325) (lf 3227975)) (node (node (lf 10604380294) (lf 8117306057544056471560) (lf 10604380294) (lf 10604380294)) (lf 1466515) (lf 12913153249393488019486) (lf 107212853870620)) (node (node (lf 1253513) (lf 7231970430594467725324) (lf 1253513) (lf 1253513)) (lf 103916399665325) (lf 1657386792527724592) (lf 1008916280780783688)) (node (node (lf 53328528793625) (lf 7674584212968361459744) (lf 53328528793625) (lf 53328528793625)) (lf 14027399365) (lf 3211529) (lf 7822284264148849655836))) (node (node (node (lf 11074084997) (lf 120952453644339) (lf 11074084997) (lf 11074084997)) (node (lf 11879686309) (lf 882808885755805756) (lf 11879686309) (lf 11879686309)) (lf 15101239449) (lf 3359063)) (node (node (lf 114910844559501) (lf 882780298453483528) (lf 114910844559501) (lf 114910844559501)) (lf 1515671) (lf 1843409) (lf 1026927927893983260)) (node (node (lf 120409073901723) (lf 936825694615896076) (lf 120409073901723) (lf 120409073901723)) (lf 4362592287) (lf 7852433461) (lf 138551552344176)) (node (node (lf 123708011454621) (lf 8707709967489032486944) (lf 123708011454621) (lf 123708011454621)) (lf 1794253) (lf 3522841) (lf 864783491727212584))) (node (node (node (lf 22541666164743) (lf 6493884492663606050824) (lf 22541666164743) (lf 22541666164743)) (node (lf 130303739076749) (lf 990899676335620164) (lf 130303739076749) (lf 130303739076749)) (lf 14832853203) (lf 3490145)) (node (node (lf 954862087519273106) (lf 6051225687487578062860) (lf 954862087519273106) (lf 954862087519273106)) (lf 12416622745) (lf 130307497435301) (lf 1008913530458210348)) (node (node (lf 103914654638235) (lf 738675005982015514) (lf 103914654638235) (lf 103914654638235)) (lf 12953526433) (lf 68727732019293) (lf 1135001673762045996)) (node (node (lf 88253503491431971867082756) (lf 6936768495413189017636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6375989319) (lf 3260709) (lf 9298167929425630068808))) (node (node (node (lf 106507) (lf 693629115714191368) (lf 106507) (lf 106507)) (node (lf 11216124835161333661736) (lf 8707854109065387671632) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 123709890928797) (lf 3506547)) (node (node (lf 1253401) (lf 8707583855704349605900) (lf 1253401) (lf 1253401)) (lf 68723570860061) (lf 68727060930661) (lf 1026927929504596020)) (node (node (lf 14832607389) (lf 7674728324857902694426) (lf 14832607389) (lf 14832607389)) (lf 8412670172896167502018) (lf 139104664527037) (lf 7084261378811794538524)) (node (node (lf 2751782947) (lf 882795693226885156) (lf 2751782947) (lf 2751782947)) (lf 5839167571) (lf 3277117) (lf 882803942651101196))))) (node (node (node (node (node (lf 155653) (lf 1062947927746248716) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 1062939679261245476) (lf 31338833158153) (lf 31338833158153)) (lf 8043744303020015894674) (lf 3440961)) (node (node (lf 1206988891270258698) (lf 7231844327605877866504) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 105564995944616) (lf 9298167940976811278492) (lf 3424633)) (node (node (lf 10330428900450345598984) (lf 7674584201973245181964) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723839311901) (lf 13429788191944845590572) (lf 900827140340645946)) (node (node (lf 52229017165851) (lf 84668704145434) (lf 52229017165851) (lf 52229017165851)) (lf 12027664488512367419458) (lf 2072769) (lf 7084306414808068325404))) (node (node (node (lf 1597603) (lf 936845487502917680) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8707746005082144538672) (lf 1417261) (lf 1417261)) (lf 134705007206597) (lf 3244363)) (node (node (lf 10805715085) (lf 792708305905909768) (lf 10805715085) (lf 10805715085)) (lf 103916265447589) (lf 53332689952801) (lf 900827138058944536)) (node (node (lf 1269787) (lf 8707709956493916209164) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 2007251) (lf 1008922877850550356)) (node (node (lf 10625756950164884652056) (lf 7231916398394055458848) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1712329) (lf 3195149) (lf 7822320292945868685340))) (node (node (node (lf 1351813) (lf 990906279244038224) (lf 1351813) (lf 1351813)) (node (lf 11611185293) (lf 936852081955356732) (lf 11611185293) (lf 11611185293)) (lf 123159665344664) (lf 3195229)) (node (node (lf 5570256915) (lf 936823494653034504) (lf 5570256915) (lf 5570256915)) (lf 3825639465) (lf 59930162520133) (lf 954870333990141982)) (node (node (lf 33537319477275) (lf 6051252716781923729434) (lf 33537319477275) (lf 33537319477275)) (lf 35738221944865) (lf 16443547829) (lf 864776900026302492)) (node (node (lf 8265006124671624773776) (lf 8707745996286051516448) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 15906513101) (lf 3293467) (lf 864785693971841068))) (node (node (node (lf 9740205152083657170950) (lf 8117197971152999383048) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 8707800059272789360708) (lf 1450033) (lf 1450033)) (lf 53332555817045) (lf 3244397)) (node (node (lf 2080579607) (lf 7674539165976971395084) (lf 2080579607) (lf 2080579607)) (lf 1531963) (lf 1646761) (lf 109964249595950)) (node (node (lf 103914386186381) (lf 7231916395095520575514) (lf 103914386186381) (lf 103914386186381)) (lf 581699) (lf 14020088513050675347516) (lf 109960827371592)) (node (node (lf 88255274414894044227608580) (lf 792723700679311396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1513262256791076936) (lf 3211569) (lf 806232303356608520)))) (node (node (node (node (lf 286727) (lf 98417028677664) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 8707854084876131860516) (lf 11879653541) (lf 11879653541)) (lf 1531287651155091538) (lf 3195205)) (node (node (lf 112711552868493) (lf 720650713478463496) (lf 112711552868493) (lf 112711552868493)) (lf 434227) (lf 53332690001999) (lf 3539321)) (node (node (lf 1253527) (lf 6936768482219049484300) (lf 1253527) (lf 1253527)) (lf 95509714830349899919687724) (lf 130307430383788) (lf 900827140743299136)) (node (node (lf 88521357615255) (lf 8707800036183045177370) (lf 88521357615255) (lf 88521357615255)) (lf 12027664488512300269574) (lf 3227907) (lf 7084324429206577840156))) (node (node (node (lf 2483101701) (lf 936852088599216188) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350157) (lf 1062946276331012144) (lf 33538393350157) (lf 33538393350157)) (lf 12618104422856248672278) (lf 3244369)) (node (node (lf 11879456905) (lf 8707655911099364409352) (lf 11879456905) (lf 11879456905)) (lf 12685058213) (lf 1585320401323032608) (lf 1135014318682636312)) (node (node (lf 85232590957989897477251082) (lf 882782499087351820) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 106115557073053) (lf 8121131109) (lf 1026943873429831776)) (node (node (lf 106113677910173) (lf 792721501656055840) (lf 106113677910173) (lf 106113677910173)) (lf 647235) (lf 3326221) (lf 1008892086491807772))) (node (node (node (lf 4764803079) (lf 1062963868517138483) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 8117504244514963456060) (lf 15906218125) (lf 15906218125)) (lf 1794139) (lf 3342685)) (node (node (lf 1728659) (lf 8117504215927661133832) (lf 1728659) (lf 1728659)) (lf 4362543129) (lf 64328208785445) (lf 900827139132686376)) (node (node (lf 51131384569883) (lf 720660607472500762) (lf 51131384569883) (lf 51131384569883)) (lf 11806208974138999439392) (lf 974935) (lf 864783497096069160)) (node (node (lf 1351843) (lf 1062937480237989920) (lf 1351843) (lf 1351843)) (lf 13758931085) (lf 3211553) (lf 900825483422728238))) (node (node (node (lf 92919001391241) (lf 6051225685288554807304) (lf 92919001391241) (lf 92919001391241)) (node (lf 62126769446959) (lf 990906273405468742) (lf 62126769446959) (lf 62126769446959)) (lf 68725718556701) (lf 3285391)) (node (node (lf 10671562903) (lf 6493974566855176880140) (lf 10671562903) (lf 10671562903)) (lf 12685107355) (lf 1630370142566047842) (lf 13087211566)) (node (node (lf 12684894365) (lf 8707655920994969059354) (lf 12684894365) (lf 12684894365)) (lf 1728707) (lf 16980549869) (lf 138548129792112)) (node (node (lf 125906229502117) (lf 7674692301558441803812) (lf 125906229502117) (lf 125906229502117)) (lf 114912724066449) (lf 3359031) (lf 936847137911209992)))) (node (node (node (node (lf 1204357) (lf 98417297113124) (lf 1204357) (lf 1204357)) (node (lf 11879653513) (lf 7674692308155511570480) (lf 11879653513) (lf 11879653513)) (lf 121510330785989) (lf 3342661)) (node (node (lf 918828892453707908) (lf 7231862342004387381256) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482931) (lf 12913153249393756520526) (lf 3416479)) (node (node (lf 12416458905) (lf 8117360102938608271372) (lf 12416458905) (lf 12416458905)) (lf 106115557187765) (lf 202317723697232) (lf 107215269593152)) (node (node (lf 87971601793174) (lf 6936714450018637217824) (lf 87971601793174) (lf 87971601793174)) (lf 44535120453641) (lf 3547567) (lf 864776894657445916))) (node (node (node (lf 4630814725) (lf 936856486645727300) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 990888681353740336) (lf 59927477723173) (lf 59927477723173)) (lf 14430150809) (lf 3375445)) (node (node (lf 14027202705) (lf 8117414143935113560072) (lf 14027202705) (lf 14027202705)) (lf 466967) (lf 15101305041) (lf 900827138327379996)) (node (node (lf 120407194837147) (lf 76972122750988) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808193998979228) (lf 8389566549) (lf 125357412778084)) (node (node (lf 123705863954577) (lf 7674692299359418548256) (lf 123705863954577) (lf 123705863954577)) (lf 876635) (lf 3408153) (lf 864777997390446622))) (node (node (node (lf 10134560903) (lf 5682227753418909384712) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 8707854098070271393852) (lf 130304007577741) (lf 130304007577741)) (lf 6376087579) (lf 3318163)) (node (node (lf 14295670941) (lf 8707854069482969071624) (lf 14295670941) (lf 14295670941)) (lf 8120639513) (lf 16443547845) (lf 878300894926897196)) (node (node (lf 51131384569869) (lf 8707583863400931000346) (lf 51131384569869) (lf 51131384569869)) (lf 12953559201) (lf 8389615675) (lf 900814493138354220)) (node (node (lf 29140078370853) (lf 990879885260718112) (lf 29140078370853) (lf 29140078370853)) (lf 8707854109071898083468) (lf 3326241) (lf 8265096218100487585864))) (node (node (node (lf 7379454317793297612932) (lf 693629114103578632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446953) (lf 1062970465587003462) (lf 62126769446953) (lf 62126769446953)) (lf 12839492372788973043740) (lf 3359091)) (node (node (lf 14429642899) (lf 7674566187574735667212) (lf 14429642899) (lf 14429642899)) (lf 68723839311931) (lf 68726792478821) (lf 900827139937992756)) (node (node (lf 121508719763613) (lf 846761398649716762) (lf 121508719763613) (lf 121508719763613)) (lf 11953868501719538221060) (lf 16980484285) (lf 864774698855563288)) (node (node (lf 8412526037914533249156) (lf 882795691616272420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 123159329734800) (lf 3440955) (lf 1062947927477813256)))) (node (node (node (node (lf 1335431) (lf 846775148047990832) (lf 1335431) (lf 1335431)) (node (lf 1409186) (lf 882802288686039088) (lf 1409186) (lf 1409186)) (lf 1810645) (lf 3260743)) (node (node (lf 1179782) (lf 738665111987978248) (lf 1179782) (lf 1179782)) (lf 1482805) (lf 12913148743045081579550) (lf 109964250185800)) (node (node (lf 1515673) (lf 846753700457709580) (lf 1515673) (lf 1515673)) (lf 103916399665309) (lf 974965) (lf 1026930679290298440)) (node (node (lf 53330676293663) (lf 8117306070738196004896) (lf 53330676293663) (lf 53330676293663)) (lf 114912455598217) (lf 3227913) (lf 7896071240443822080028))) (node (node (node (lf 13221568645) (lf 120954265763910) (lf 13221568645) (lf 13221568645)) (node (lf 12685025453) (lf 7674728343549600366652) (lf 12685025453) (lf 12685025453)) (lf 14295834777) (lf 3408215)) (node (node (lf 114910844559497) (lf 7674728314962298044424) (lf 114910844559497) (lf 114910844559497)) (lf 1466519) (lf 15101206689) (lf 107212853608476)) (node (node (lf 981871590655615122) (lf 8707800028486463782924) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341807) (lf 16980549861) (lf 138551552344184)) (node (node (lf 106113677861009) (lf 882793492593016864) (lf 106113677861009) (lf 106113677861009)) (lf 1794243) (lf 3162395) (lf 900812289283047464))) (node (node (node (lf 40134926082057) (lf 6936606350433440595976) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 107758448328772) (lf 130304812884109) (lf 130304812884109)) (lf 14832853147) (lf 3514795)) (node (node (lf 954862087250788484) (lf 6493947545257412608012) (lf 954862087250788484) (lf 954862087250788484)) (lf 12953526441) (lf 134705543946405) (lf 107213927350316)) (node (node (lf 121506840682651) (lf 7674584209669826576410) (lf 121506840682651) (lf 121506840682651)) (lf 12953460897) (lf 68727732019261) (lf 98965711093812)) (node (node (lf 88255274414894044227608610) (lf 7231916400593078714404) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1712209) (lf 3309861) (lf 1135017065582559304))) (node (node (node (lf 221195) (lf 8707556831907562078216) (lf 221195) (lf 221195)) (node (lf 106114751766697) (lf 1062963868517253200) (lf 106114751766697) (lf 106114751766697)) (lf 139103053717661) (lf 3539315)) (node (node (lf 18143619768329) (lf 6493992581253686394892) (lf 18143619768329) (lf 18143619768329)) (lf 35738221977645) (lf 62129722662957) (lf 107214464221236)) (node (node (lf 121508719730829) (lf 8117450182627737239578) (lf 121508719730829) (lf 121508719730829)) (lf 7822338331541218279556) (lf 139104664395965) (lf 7895918118056491204636)) (node (node (lf 3154452519) (lf 8707745998485074772004) (lf 3154452519) (lf 3154452519)) (lf 5704933395) (lf 3309885) (lf 98415686500364))))) (node (node (node (node (node (lf 286725) (lf 806232304564568090) (lf 286725) (lf 286725)) (node (lf 31339370061833) (lf 8117504231320823922724) (lf 31339370061833) (lf 31339370061833)) (lf 1744981) (lf 3522881)) (node (node (lf 9887652997285959254020) (lf 720650711867850760) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 97318323159184) (lf 9298154428528259072156) (lf 3449251)) (node (node (lf 1261038684137005064) (lf 8117306059743079727116) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 68723570810925) (lf 13429788193594314358828) (lf 954870335869190202)) (node (node (lf 52229017165847) (lf 1062934181703106586) (lf 52229017165847) (lf 52229017165847)) (lf 98530627489893313900199942) (lf 1843393) (lf 7379454319987958022172))) (node (node (node (lf 873787397950718084) (lf 1062947930162167856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 33538393350181) (lf 936845484885590064) (lf 33538393350181) (lf 33538393350181)) (lf 14832804037) (lf 3342667)) (node (node (lf 11879456909) (lf 7674638242969750470664) (lf 11879456909) (lf 11879456909)) (lf 12685090997) (lf 53332555735073) (lf 1026927927625547800)) (node (node (lf 32437673631771) (lf 882782497476739084) (lf 32437673631771) (lf 32437673631771)) (lf 106115557138605) (lf 2007219) (lf 116561319690324)) (node (node (lf 10625756967207516225564) (lf 792721500045443104) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14027399305) (lf 3244301) (lf 8265042150715703230492))) (node (node (node (lf 1613957) (lf 114355518177331) (lf 1613957) (lf 1613957)) (node (lf 15906218149) (lf 990895278289109052) (lf 15906218149) (lf 15906218149)) (lf 117661972889752) (lf 3244381)) (node (node (lf 10109185075051814371347) (lf 990866690986786824) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 3825639449) (lf 55531981545509) (lf 1026927928028200990)) (node (node (lf 51129505521691) (lf 6493974574551758274586) (lf 51129505521691) (lf 51129505521691)) (lf 11806208975238779568176) (lf 16443416757) (lf 85771571560476)) (node (node (lf 8265006124671490523280) (lf 936836688792567840) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14027432077) (lf 3326235) (lf 9298023798844391161900))) (node (node (node (lf 9740205152083657170948) (lf 630578720930889736) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 62125695688749) (lf 990899676470018116) (lf 62125695688749) (lf 62125695688749)) (lf 68725987057749) (lf 3260781)) (node (node (lf 5838675991) (lf 8117261023746805940236) (lf 5838675991) (lf 5838675991)) (lf 67624193450011) (lf 15369576617) (lf 117660831105070)) (node (node (lf 121506572230797) (lf 792718201510559770) (lf 121506572230797) (lf 121506572230797)) (lf 680003) (lf 14020088513050675216444) (lf 123154966904928)) (node (node (lf 125905424130211) (lf 8707655926492527198244) (lf 125905424130211) (lf 125905424130211)) (lf 1513271052884099144) (lf 3309873) (lf 882780298319126536)))) (node (node (node (node (lf 286739) (lf 936847139521822752) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1062939679261442084) (lf 12416524453) (lf 12416524453)) (lf 14832804051) (lf 3227973)) (node (node (lf 774704907479523460) (lf 8707583853505326350344) (lf 774704907479523460) (lf 774704907479523460)) (lf 483379) (lf 53332690001951) (lf 3187075)) (node (node (lf 88520954929289) (lf 7231916387398939181068) (lf 88520954929289) (lf 88520954929289)) (lf 95509714830349899919622172) (lf 138554371571884) (lf 1008913531800387648)) (node (node (lf 10805829787) (lf 8707854079378573721626) (lf 10805829787) (lf 10805829787)) (lf 1646665) (lf 3252619) (lf 7379472334386467536924))) (node (node (node (lf 4630585349) (lf 936852084572684348) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 8117504237917893689392) (lf 59927477755949) (lf 59927477755949)) (lf 12618104419007622332438) (lf 3260753)) (node (node (lf 14026940553) (lf 7231970428395444469768) (lf 14026940553) (lf 14026940553)) (lf 16443154597) (lf 15101305041) (lf 878300893853155356)) (node (node (lf 85232590957988797898440714) (lf 8707745985290935238668) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103915996946589) (lf 8121131093) (lf 123158389456992)) (node (node (lf 88521357598865) (lf 8707655924293503942688) (lf 88521357598865) (lf 88521357598865)) (lf 745551) (lf 3358995) (lf 9298185919634883772444))) (node (node (node (lf 4764917767) (lf 1062963873282097232) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 936852082894962748) (lf 130304007577765) (lf 130304007577765)) (lf 6376104027) (lf 3162463)) (node (node (lf 14161240211) (lf 936823495592640520) (lf 14161240211) (lf 14161240211)) (lf 8120705081) (lf 16443613413) (lf 1026927928699289640)) (node (node (lf 33537319477261) (lf 7674566195271317061658) (lf 33537319477261) (lf 33537319477261)) (lf 106115557171361) (lf 206716307161204) (lf 92368641327144)) (node (node (lf 1351717) (lf 8117504229121800667168) (lf 1351717) (lf 1351717)) (lf 15906611405) (lf 3244321) (lf 1008905280094470196))) (node (node (node (lf 6198790635083801870468) (lf 6493947543058389352456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416605737) (lf 114355518177350) (lf 35737416605737) (lf 35737416605737)) (lf 12839492374438441861204) (lf 3441009)) (node (node (lf 10268893319) (lf 6936696424625011425292) (lf 10268893319) (lf 10268893319)) (lf 103366643826842) (lf 1941613) (lf 138551552344110)) (node (node (lf 14832378013) (lf 7231970438291049119770) (lf 14832378013) (lf 14832378013)) (lf 1613893) (lf 16980549853) (lf 702645112269930520)) (node (node (lf 6641602578041397330052) (lf 8117414159328276348964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 123159329734856) (lf 3424567) (lf 936823497270362120)))) (node (node (node (node (lf 1335429) (lf 936838887815667748) (lf 1335429) (lf 1335429)) (node (lf 12416524425) (lf 8117414165925346115632) (lf 12416524425) (lf 12416524425)) (lf 14832804051) (lf 3162439)) (node (node (lf 10671497351) (lf 738665110377365512) (lf 10671497351) (lf 10671497351)) (lf 1532083) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 1319065) (lf 792710506539778060) (lf 1319065) (lf 1319065)) (lf 106115557187757) (lf 202317723697200) (lf 1135014321366990912)) (node (node (lf 1318945) (lf 7231862355198526914592) (lf 1318945) (lf 1318945)) (lf 44535120437257) (lf 3383707) (lf 1134992876326207516))) (node (node (node (lf 9463472261) (lf 107764152778820) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 8707854091473201627184) (lf 59926403915789) (lf 59926403915789)) (lf 15101255881) (lf 3391829)) (node (node (lf 114908697043081) (lf 846751503045066760) (lf 114908697043081) (lf 114908697043081)) (lf 93696104730989123072213014) (lf 123709890896033) (lf 954870333855924252)) (node (node (lf 120409073885339) (lf 1062926485121712140) (lf 120409073885339) (lf 120409073885339)) (lf 4362592315) (lf 8389566517) (lf 1135032463510175844)) (node (node (lf 88521223381137) (lf 8117414157129253093408) (lf 88521223381137) (lf 88521223381137)) (lf 12175328519692063621130) (lf 3424537) (lf 774711497971826728))) (node (node (node (lf 1237127) (lf 5903588682303826657288) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 1062952873400975420) (lf 103915460010125) (lf 103915460010125)) (lf 6107586587) (lf 3342687)) (node (node (lf 810733705035399300) (lf 1062924286098653192) (lf 810733705035399300) (lf 810733705035399300)) (lf 12953526453) (lf 16443547813) (lf 878307491996762156)) (node (node (lf 10805813403) (lf 6493992588950267789338) (lf 10805813403) (lf 10805813403)) (lf 106115288670369) (lf 8255266875) (lf 1008900884195442732)) (node (node (lf 55528357437477) (lf 8707854082677108604960) (lf 55528357437477) (lf 55528357437477)) (lf 5436465223) (lf 3195173) (lf 9298113886230101524552))) (node (node (node (lf 7379454317793767399558) (lf 7674539163777948139528) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11216124826914795126824) (lf 129749620604998) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 12839492374438441811996) (lf 3391859)) (node (node (lf 14429708439) (lf 8117288045344570212364) (lf 14429708439) (lf 14429708439)) (lf 68723570860085) (lf 59930565189677) (lf 954870335466537012)) (node (node (lf 12684861581) (lf 8707709964190497603610) (lf 12684861581) (lf 12684861581)) (lf 11953940559313576148996) (lf 16980353213) (lf 900803495874592792)) (node (node (lf 8412526040113556504708) (lf 7674728330355460833316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 123159329702032) (lf 3178813) (lf 806234502648332300)))) (node (node (node (node (lf 1597575) (lf 98418102419504) (lf 1597575) (lf 1597575)) (node (lf 1523884) (lf 7674728336952530599984) (lf 1523884) (lf 1523884)) (lf 16443416773) (lf 3342663)) (node (node (lf 1294480) (lf 8707601867903835865096) (lf 1294480) (lf 1294480)) (lf 93091568025198314593337380) (lf 1843297) (lf 123158389719136)) (node (node (lf 101715631349897) (lf 7674692288364302270476) (lf 101715631349897) (lf 101715631349897)) (lf 139100906021045) (lf 1007733) (lf 109964249923656)) (node (node (lf 53328528777241) (lf 738678306127511584) (lf 53328528777241) (lf 53328528777241)) (lf 1646789) (lf 3260681) (lf 864776897878818844))) (node (node (node (lf 1155205) (lf 12013256774) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 8117450201319434911804) (lf 11879686285) (lf 11879686285)) (lf 15101141145) (lf 3473751)) (node (node (lf 7674638256168252833928) (lf 8117450172732132589576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12349489302) (lf 1843361) (lf 107212853674012)) (node (node (lf 981886983818403986) (lf 990868890144440332) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341791) (lf 16980549845) (lf 756690508969213980)) (node (node (lf 123708011454609) (lf 7674728328156437577760) (lf 123708011454609) (lf 123708011454609)) (lf 14631403714) (lf 3195163) (lf 1135001672419229740))) (node (node (node (lf 9740061028098481635332) (lf 7231754255613330292744) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488437388) (lf 1062957271447289924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698569883) (lf 3441003)) (node (node (lf 954862087519223940) (lf 6936669403027247153164) (lf 954862087519223940) (lf 954862087519223940)) (lf 12953526425) (lf 1099008066820014244) (lf 107213927415852)) (node (node (lf 10537361549) (lf 8117306067439661121562) (lf 10537361549) (lf 10537361549)) (lf 869298094524989600) (lf 68727329366109) (lf 102264245977146)) (node (node (lf 88255274378863047984037892) (lf 792723699068698660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 62127843434569) (lf 3457321) (lf 123153356292192))) (node (node (node (lf 1155085) (lf 6051252706886319079432) (lf 1155085) (lf 1155085)) (node (lf 97318390276241) (lf 1062970465587019868) (lf 97318390276241) (lf 97318390276241)) (lf 9298167940976811344076) (lf 3252619)) (node (node (lf 1261025489527685128) (lf 6936714439023520940044) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221977629) (lf 68727060930605) (lf 107214464286772)) (node (node (lf 8117414157133615939724) (lf 8707745992987516633114) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8412634141899923931268) (lf 139104127525053) (lf 8264852999531353325596)) (node (node (lf 1384489) (lf 936838887815823396) (lf 1384489) (lf 1384489)) (lf 14430150867) (lf 3326269) (lf 936847138179645452))))))
set_option maxRecDepth 524288 in
private def p26667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30407d81ff053a2e941018ba7013a004c0298ab501ba231c2038474974f028c05488c4974b2e94054809d00262a441d78ab501ba101c23a824514012e964ff8041039a2dca5a7c3af138e2d3c05483c70cce19b43248ab5139211cc5d1c49f07e92e861128227045e281453880a915792e7e5b188c5173b02a404f4b9b8cc6199c348866d0bca17ec13d830f04060b9404f80a1015200744ff824504352e5e5ca8a93068a106c1d983b1075e02142d585a30b4a195434786910cd2179c2fe85bd0b9a140c13d8313034629c44c3829d025603045cb88cb1733014c057809c972f03ec1018a05008a035c06e841d02fd2e56117822d126d2d5e333866d0bf62d5a549c3b3169e2a4c4794b718c0216b25a9c3b30292021257fc3b316a5106e20d818107b20ecc1d78b71031e29245a689850cc21a3c2de8b9515fe24d25cac3b3075e02945c9812d029a2ad45394b9385ca2e461118b8d803a02725b8c3d914922d9c1ec83b313962d3433486550b562dc44648053013a028c5a9893496e30f644e58b4d0cce19b43248b7114e60d145b386630d22179413d85fb0b9a29dc20d818116b6080c49a8a0307a201045c68141171f091404a4b8d83460c4c07d829d02f210740704b8b8cda17425c4c053014602725c3c14f028a238a5c2c3b3075e19845c1c68f0b7a2e0609682e5167b088c59e821e95ff052457f45eb8d2219122f1c51d0d0e178c131451d8bde17ac15b851d05452dfe20e848096fb088c5bdc025077d2dc61d78b7a88370f6452483d908362d74464841b16ce0f6453b8b5b126a2da6052809e95fb05ac0e247d3814a2d44009809a88370f645b88b6311922dc41ec83af16d20d145a686630cce1a44336862b0c920284009801f00ae106c5bd8a7288370f641e8841b07d60e3c1cb8afc88370f6441f849f16fa116c21985290ade106c15f87d305be11125bec3d1077d2dee2538b6096f3199c5bbcaa908e52dd6050801f077d2dce12281ee96e30f745b7c26516db027c5b5c0a100a602fa5b4c3d913952d9e1128b67149608ac56689ea96cf0894113822f16cb2b345024b6380a6028c04d4b6182a611ca31dc36b079a010c5b040eb81d618ea57ecafd14b92d8626c837e96bf032c5654b5d80a602ac04d4b5b80562cb25acca4b126e028400d801d00a6232c0158aa10b5619542fe8b57028205540a48a751596261a5abc30f16ab0b941114b53829e02125a6c3b114ee2d345244b5187a202940b98090969f0ec44e689b3169b08bc2814b4b8b4a198c1d88503119624dc5a4c02b15412cb61d88b2c968f002c0314b45816202725a1c02b00c52d064e68b3311e52cfe06c832901b9170e33685c2967b073412f42ab839a0aac0fa4b3b839a088a59cc03d00e915c62b88528966f07340f94aff8cc219a434786550b7a16ac57f4b2d965a2a8259ac42101b12cce2b1823902aa2cc62818a93952602121adc35b057d2cbe14d8299004d2cb6549850296572c740504b29823e01c2593c0fb034201d40ff827a964b19542f34af980662be2591c2bf1643085c08c8074963f011c1e48afc963b064415f4b1b894e0faa58cc6550cd12c5e1e68094962b01241c04b13807a0e841c04b11883a121a587c117038d2c36476814b1355189e31383b6961718343154b0980662c1e55083e5160b16b4300863296072a842d380630b3b19fc2ce496b8d22198a301c60305410bae0a8896a824f0a3c09382ea96032bdc5504aff81020014095460d8d22183257ec41906f92bee54a85a295f302041ba8af78b5a180430a4af58c9e1a3c3144af3823601c22f9c6970be52bc60a5886a885f03ac1fd842e95bb2b741504aef874a0fba576c12100e12bae2078528853f152c164829e95d30ffc2194ae7822e035a571c11b01b918ee2a5852f151a1544571863a85430a3415046378d2a18da572c8f311e20e4447a4ae38d2e1a02339c2d30a9619ca105c5df04152b8616b81f495bf1814342c6870d0919ce10585510bbf177c339868883ab0b4c2a5828d0a62075414fc551053e2b762f4868295b7107406f4675834a1694303c6910b9916562ca86068b6f1a1c2db45978b2e19d429145b58bd216d2301c6030bd31a542f445ed8b2e17b415b46718ce619c22dcc3910fd5164e2c985b895b322641c8889495af0a5c29442b1852a0ac256ac11b00e90ba614782e895a71a5c31d4ad190c6217c1c88860959f12cc08b816f038d2b360e6821c9597117409e4ac98a7e1602563c16f158b109c2404ac3819604f2560c173157f010c0484abd80822a4255dc16b157300fc048435986b20afa55bc25b07a6010404946658cca183e33f860e956b0f4401f817901212a2e0218a8a9567178c34385ee9563010c1e68092955f169434885e4955b0b8415f458f9542169c2c7860f06ed2aae2d48aa98cda1922553c363099600d41bb4aa5849a1432551c6130bbb19542ee4a8f80622a3c550c07b01052a6e05d8a9a953f00d41018393153b01340314a9b847e2a4230bc68f0c2d2a661088072952f0f141f9410f821e0afa54ac68f0b792a4e33486550b552a461e38092951f077c2d385d98cfe176232dc65d0cb52a361fd842c83d7079c0f5802695170f341bf4a89867606741a54a87886603c42254a8584fe022c12f4a8384260afa540c2c305e60d1a2a7c54b0a9d) (q (ReplayFast.packedGroup 6 0x27c0508057091a127c57085d30caa179c13d820302f21df65a789fe891b0f443d9808b090a1dfc22d848d08661df25d8c30d07b22ec45ddca730ac629da5dcc9cd0ac627225dbcb51014a2d325d8c83f17620c325dac0a315692ece0298037014601ca5d3c3d1174d2c460b3845d16212ec61e88559174f05e42588b9e974b18cc2eac6010ba92d5e0bc8484907f0c3441f8ba117460f641d983b116ad2e8e538856314d92e8649b856312652b861a281a6907f0c34570883f0ab212e40b78b9f883a12225cec22317370074050483f95c20c341dd83c9107e12e441c8559170e0aec02b8b2a970f0d6c2c4483f972a0c342ac83b107b224d453b883f14ba00cc55085ab0b5a195430086690c2a14042658a03170e073404f8223031e0bba5c3c4b907b20eb405588c9072e0dd4203848303721622593c2ef04452b865ca830d0ab209941d88ae1170e29c449889c715fe053c1a285ab0b4a195434886690bce1734280827b098607fc593809d013e004c00e8053030223140d38203093e2e6c4ff4b27938e24c457f85ab0caa0ec45934b87972a0c342ac826507620f644e5893514ee0d1457f814f0b56169432a86910cd2179c2e6850104f6130c0ff8b87013a027c009801d00a6060446481a70406127c5018b9b8b1207d45cbc2d706bd2e1e1d883d9139624d457f85ab0caa2c9e33485010986053c13280bf164e0dac01e83a106fd2e160c081a695c32e1c1e48b9504ca0ec45c28a711262271c52c8aff068a16ac32a86690bce140413d84c3099607fc57089fe970b2e5413283ad07b2272c49a8a7714ba0d145c28aff006623242d583970caa163c2f384c3099609ec50181ff15c31d8404e835f002600745704b9383ea2e3e15482be970f0f245ca8265017e2e145388931138e053c5934b85972a0f644e5893514ee053c5c24b2784ca02fc02983b307622e1449889c714b202141a285ab0b4a195434886690bce173428084cb164e27fa5c2c05307660ec41ec89cb126a29741a280850b56169432a86910cd2179c2e685010996280c593c0a1007606040d181a707562c9a05cc0b907e92d9e0bc8b4e96b303ec06c4b5794ee2ccc5394ac787922b1a5a7c041171d2d2e01080d69683022c06b4b31848a2b3256dc15f0196035a0acc159166202422fcc6910bf12a4e16f835e8fa7037420dc29d03c90e7615480dc861b1f4c186839d014a106c56d8a448fa70c341ce80a508362a4c56d80a50fa6063c4c0814d156a29b23e9c141014a1f4c04d8a6d0036004c0a6809113022cc61dd813c95270c341ce80a508362e845498181031e2b6c1d983b1075e29c44c08afd8a062d3c3304a9388360e7418680a515262b6e1e384c107e92a4e3e98ba1014a0ec41d78a71169629b428183410cce19b43248473093e2bf21cec30d08362a4c525891d148a08c45ad8b2d016622c4014803300a628ec1ce8aec95270c3420d8b9515b62cc40598a93031e2d04471898716b62cb443a80290066014c0898071073a25e25a0c0b3029a052449984b7878612dc1fa4a93861a106c5ca8adb15262cc64988b3102922d740c78980966329c44988b5b11892b6e5ca830d083609941d983b1075e2cc40598adb0302063c5a08503126e261c04285a3169f1a3c2de8b9302592d061d98669170a195447185ab01092b6e186841b172a2cc4549c0b3013d0c3620d83b115260c345258a4501520f1c5b385030cce19b43248adb02822ae256dc3af07ea127c25a8473148d0c36549841b17422d040a08b4f068a2eac0a98141076229c45d48a6d0a0600fc065845d0cce04fc33682e50bf60c3414e8ada969f2eac4e34b4d802602725a0c41b15262e841d883af16820d145a68181169e02a41e38b5716b21a4433185f90c8a140c187898705ca2e8c2398a7502ce11740488b7f802a04fa5acc3c701522e9a5abca9308362d045a68181169e0f1c054834517420ec41d78ba50a062e8c0d385cd0d2219142398ab514e92d3e1a28ba1076229bc53885030cc62e9434889810b9a069c24f84a314da0f440b3845d16fd2d365a0834508362a4c5ce8b4b97422e7c1d88a711736140a5a0c41b169e2a4e20d8a9314962474522823116b62e644584a9388360ec45ca8a9302822d041a28b87029e054c49b89330a06032c22e86630cce04fc348866d05ca17942fd830d04f60a7456d8039008a2184101890296830ecc1d889c7139a23cc5a08b5b165a27244438033137a0dac1ce8b1e95272e5420d83b307622a4c1a28b5703022cc45a58b9716b22d342818937010a169434885cd034e127c2518a7507860fd25acc3450cc61a442e685e50346069c13d8b59175f014c04e4b4b88362e545988a93068a2d5c0c083b1172e02bc5a586910b9a17940d181a704f6127c5ac8b4d0a06128c53a8bad87862bba5acc0fb068a0ecc33386690cda19542fd85ab0626021414e893511c6218425182031266240c02280cb02c6035a598c3b3076229c4598893096af2e541d880a1003a2d645ca8b56972f2e545498265076204945d78181172e24dc5d68502975f0d145ca826507622eb45acc50316b12eb61d986690caa16ac0428935030a2e125d5c0a9078e2ae25d4c9c7028a26025d3c5cd1746069a5d2c34507660ebc33086630cce1a3c348866d0b7a17342f285fb0c9204ac0d1827b0626) (ReplayFast.packedGroup 6 0x2d6c1d284bb07b60fbc5de8a4107262efa3eec59b0fa31a442d247c587861ece1d2879f896a0fba3c0c36d077d1dd6203844a8ee70dac024837e8edf08941158acd11fd198e324866d0c2117ee00d809a8983063c5af406784c6019c1f6c0b3026f13045e340678f02098c05c83db00ce050409b814f02a62eac49f4137828227540aa8bab11f104d625d83f480cf098c5e08263097602e41ed878104c6019c1a28265026a250c577822d026e0af63a38759013e05fc09982c4826f0f6c1e08a6b14fe250c05783ed0bf6235c2c28393177e1f7209ac775045e02e41ed878104c6019c1a28265026a1af43c9876f058a0af409d83be826b09943c080b907b6098c0338345045e1dd4331817f026e04d40998b7c826f08bc1328b75026e0b141af87c90f660b7c0cd87728cc7198c3cf87c502fe04dc16245fb877217ea3bac22f01720f6c3c0826300ce0d14132877507ee1d841af82dd05ae1d6412f81cd013a004c27081f48f6b014c01c806e8eeb02e41ed878104c6019c1dc822f068a09941f685fb06be0aec16f844915d2112a2fdc7d10f3e1f140bf825f058a032c02281cd052e04cc01387b500ae066c15f811d0ee9019e4ea89d9045e17ec24f806707620ecc59988f8956712bc24284810a7e2baa3c0c263095e1e023f7c2bb03290af60ca82bb057a0d7c17787ee8f032eb4131476f8f3e1eac3c0819b15261dba3f7c2c50f8919de33b814f028a054c47346778cee05540a688d88cef23dc0a489508bf70ec41d785630bf5199e14b82ee8cc71c4c1df4659853a0372131c0b907b60f5c527826301720f6c1eb86590cce198c0c7898b176e053453c466784c6196405280b907b60f5c1d983b1075e198c0c0818f14fa262c5db85f714f2158c57e466384c62da432cc26301720f6c1eb86590302063c4c585f71276052413283b3075e02145c185a28cc329e40aa893a8cb3098c5ae80b907ae0f6c46780b907ae098c2fb83db0cb229e449d8a7d0ac62d6a32cc3d70bee0f6c49d884914fa2d6c2ac84b9178602822fbc22f0bed17960ae8b5e84c702e413185e48bf72de428145e587ae178e1ed8a4e858b2cec12f42b98cee148a131c0b907b60f5c1d883af0572196453c8a7d13a2158c0a9822f068a140c33086630cce1a3c348866d0b7a17342f285fb0c920c4c1878475053a101c423818104f2098a147c3b3075e0a3a13cc03f02be032c06f4263868a0c4c18783d704f209ec0d18b89058a1fbc1318876858b0b1419e81fd051a03f410185e2909700740f9484785ca2e7232cc2b901720f6c1eb83b3076229e449d8b3314f90ae625882b88bef08941138acd14150a3e187812d152a17da131c1fd07660ebc1878313051e0b1419e812b0186098a2f3c3b3010912a61b583a3163d0ae605c83db07ae0ae453e4263856e2acc13142b981720ae442583d1076208bc28186670cda17ec33186910bca17341ed83d7109227442f3856f095205040a2898b08ba1476575848089530d14231830f06260a745938181108e09e413d81a3034e07f419e82c51712233c10180fd0a3a12a43438658964f0d145b188cf04f607fc10180a11412004c00e8b7290970ec411782b90a0619a432a85ab01721f661ed83d712762bfc4e842b98572156405c85e787ae0f6c4e885e707a21f641a28265091a11740bc819505760d7c3cf47d982820514242845d1315179e1ed83d71092123422e855d81420074593448d87a22d5a15cc0b9091a15842ae8559045e0f6c1eb8265127627441a2814f15fe16ac2d286550d2217345b68181034e0f6c1eb893b0bce09ec0ff83b10cd2140415c8bb114c50ae626183db07ae1314186846304ca0ecc1d682b915f112361e485610aba1564117846307b60f5c13283b307620eb449d8a6313a200cc1a2814f154216ac2d286550d2219a42f385cd0a0209ec26184c503fe2db40c081a705722be4186c38f09d10ae64258847080e12a432c8687057219e41fc852281730c342468a4b17721f645dd8a4709822f1448e83c701712f26336859e978b130405983f5016608c426083c114760fdc1c78bbf80662a8457b8bbe8fb32ee42468a4b1776291c3ec891d178312ec03347d9846212ec1d889b302a20ecc04285ab0caa19a428085ad0c0219341d78bbd14762924251847106e20e943ec4bbf875a0dd4233876707da1f625ddcbb9095e2eb45dcc48d148a2e861ec8a48972b17ac315477f87922f02246c48d097612345ca8067878e1dfa032c067000201925cac30d177e12341d983ad172a2e845dc8a7502aa2ef452f8033010e2eec2d686010c2a2f144e680b307ee0e3c1ba84670ecd2f1653a8155172a0ecc01980870b4a1a442e685ad0c0219341d78345094606a423880fb080e0e942254bb9861a2efc2468ba1172a2f1c0598bb915de0ec41a28aff0b56195433485e70a0209ec26181ff178a2f1e1d283f6978b0fb42744bbd87822ef25e1c057170d2f061b583be977f12342578bad09192ef61cc83ee97630ec43348501098620fe213854986d6011c1c142b98b120d7c15c82d70a9214a23bfc0a907e9174e0e681f4891b0c3441f8bb114e22e8c1178bb707a215642468b110302271c1a283d117522e244628179173e127c57085d30caa179c13d82030ef912361e88b1114de2d8c46289c7068a0f445d48981030a))) (q (ReplayFast.packedGroup 6 0x19c1eb85131495020e0338ab30112020c04683db107203ac0c782bc81d7020c04f408d813e063c16f4083811a02240338ab30bee099405280eb07b620e449880830356063c0d982ef13020b141d6408387620f6c53880a512620ecc05588c50056020c2d586550cd2141426185ad0c0219342fe8839075e0a3c2f28a6d02aa11cc24881f9058a097c17280a10622004c02b829d0ba611f610782be83f3055c3bc40eb811202ac052808d00ce2acc2fb826514de233c02681f90302063c07541f9876229f42fb80a512760ecc05588cf0056020c2d586550cd2141426185a50d22166c2d686010c9a17f413283af15fa17943308a7908e611d423e81ff04ea080c189830f14120a7417282c503e307e400b81f088fb101c24f897488c30e3c225408d8112019c559855908fa12e4046855d07b620e4230455d9092118604f8191170d023613280671566022423e8bb70bee02340c081ab031e06cc33382c501d60f6c4988981075b05243c6826d0f1503ae49d898b16a605242d485c30ef9023604480ab00ce2acc23e8bb7097215642fb83b3075a03ac1ed8a711262231427d802b010616b43008615051e057422e877f0906023452c428f90721572075c0890156019c559847d176e12e42ac85f707660eb453e893b119e13ec01580830b5a180430a8afd02ba11743bf848314c6023620383788113019c559808908fa0a3c1ed884913a229e41a28153011a03ac04f82df03260afc01f815f019604743a282d701ad0b7e42482bd85de2e42075c3db13a2054c1a28a7d0bee09941d787d90b5616b42d28b6f0caa180434881810bfa19342e6830f08e611d40d182e5093e101c07d82c50ea60d7c225844505ba0eac2158749119e016c15e408d80ce2acc044828f07b6274453c8153068a212423e826501d606042de808d032600fc065815f08c20d7c16b82df01ad11863ca826b0f0a0afc08e82d901ad023642482ef007e088c10f819500420094046808b01da0efc06c840108c116f61ed89d102a60d142fb8265075e02fc3ec85ab0b5a168c2d286550c021a3c34885fd0c9a16f42e6831308ea1df40d1829d080e262c07d80cb00720372075c0671566022414783db13a229e40a9834508fa2bf45b780eb02be1e0c2c2877a81d7019c5598089051e0f6c4e8834514f211f40a98b6f15fa2124050801b00ae057c09e845f08660afc3c4858505822b243ce87a101d61e6a147cab308fa17dc1d78a6f138e29b4251834502a611cc32586490c8a195433686910bfa16a42e683130bce0a741478930891b064c15f428f938e0d140d381a9030203ec147803f15b511f65d183db14f2158c53e408980ce2acc044847d0b7e2ad41ed89d1068a17dc132893b091a1f622dfc089156a019c55989c7068a11f404485f704ca24c457f848d829e16ac32a85fd061e0b94162875b0b0a1d4a23ec47d0112019c559848d07b629f427d8ab503022c42246c55908fa02240338ab30bee29c427d8ab5138e0d140c08265075a24c457f814f0b5a169430086910c2a17340d18ae101f6127c2c4835f0576065422e877f0eea296223ec09f0113019c55985bf108e02241ed884908fa0f443cb83d107b62124177848d0ade2df43dcc45b0a5111f61ed8a7d13a20d140c085f704ca0ec405f893b0fb2053c2d585a30b4a195434786910cd217f42de85cd0a0a0c3c3be8ae109860b944c5849f058a064c3dc847d0b0a1e3223ec84908fa0eac25a47b984ca1efc3e3826b06be085c3dc4089908e019c55985f710722ccc1e880890f2f11740b38797090e1e8e20b8b568f2f11742b787818f0214a23c4c2650f461e5c1af826b05ba1e22044cb3307a220e4177821f16fa088c045808908b60654010852901da10a406c48478b7e019c559884707b62dbc5938afd90921572423c067156617dc5378b6f164e0a3e4e38345175226040c28847051d16fe0338ab30ab22bf40c085bf07b629f427d8b11091b12c40bc83d107b62124246848916b7116c5abc4290a512c461ed89d1068a17dc13283ad12761f640a785ad0b461694300868f0d2218542de85cd03462b8407d849f0efa262c22e877f14c61dd6019858f06f20e3c3ba477d87660ebc5c045bf8302156455985f714e213ec59983d116220f444e383450ab20ecc1d78ba9130205e45cf849f034e173434885bf0bae04b409582f7001e00140f1877c9667271c1a2818104ca02fc4988aff029e169434885cd03462b8407d849f07561124574c44b01ee2ba2593c16716bd2bf62ac8ba716dd2ace1eb83d90a2629da4eac65505ca17f418749b7842e0afa2f8c2b70c1217c24bac06300be0e3c490c0fb089519ae34885be8ba306a40328bc90ba1104e2098607884614a225bc6070c8912d62258aad09d10af61d883ad0cd6187c28284c309d20e3c1c54263807608440fc40b986d60f041be406780ce098c05c83db057a05045d58923096a248425b8a53029625d44b9c18f013d24861ed8831028226e40a1815112ea294c22e83c3156512d652b814117561dbc49180af016622dc4dc8b5b028605442ac897514a611741e184b50909237e4b988ef11be051c4904973936e050c0a88972936f26dc0a589488edf08c43b742bd80ce098c05c8bc107b6295c49187c514a6275409b8a57124608c413282bc93ab08c41ed80af116e) (q (ReplayFast.packedGroup 6 0x2eb63328a3c9643032c01c8579883a046c06c4417882e1012214c3cf0af210a424341c19706020204cc3d316410226044809903820f4c5d6821d002e02525d6c089049a0702590c24d01290706590812103812e8e1148aa083832c845d18099105a02ac03b821703812eae259857309092ea626184e8974f10ac203844697470eac590406f807601ba0e0cb1d03812d7658e8b5c973f02ac5d74b91883a036a5c3c2d905612e0e57b83769703035c06c854705612de62b9850e964f15642374b21923e22cc5938b211489038607081da96432de450a808906fe28f457e8b20962b27b42698b1496f320b41ab4b7586d60f2c1df4b7383fe018a59ac04716690dfe1e584d1008e0dfa5b7c3cb09b61dca57cc22904062be40464b63841a13a2070c29d01b7038400a80da96af2d243ee8b4296a7090410e4b33831e0282593c91f116600ac4168a45073e28f45908357142a08a454f87dd15410d5e058867d03222c74541835705152c86044866113d92c7e02687c70b452c561e785090af21e063dc87808ef7063c3bd4b13849e0834588c04503e6008406c4aff8866111228ec3cf099e1ee428e4afd84522a7c57cc7dd169120fe41f8b4895b7089428647d9849a024a04cc0990156014c0908adb07560262123c247039a08443ec4aef871a10ac2244adb807201c2276c5ef09d92b06120879c95030f3c2b98508835b1f44042409982d622cc044891f013209041238a1513da06b45224779897e16220d6c1ad028200ac04385a91552169c2ce820301122a7c0468a3d071e0dac1e584d106f6101c20c8a4d0ef22a0428440d38092136c1c14099923e2b0451e8a45116602640698a14959702740d580a081a702240d681410056021c2d3859d153e27b40e680d2958b133c2944ac18f3a022255fc7b9077d2ace04d8a8d80ae0afa545c42107052a062ac8474835b05ac0d64289898614320d6c0890cc2247c11289ed0452285404cc0b1043a00740d6809881a7050401980810b4e1674026839300c6134c0ff81f101a607ca0d6c1ad0511107e208841f0a5125d61ae8288823f113c238410f823e043a423cb71010120fe0198393011a075c1bb47d98076134c0f947c78c2e0e2206ac0d503ed0c3601e842106191efe3e880808f43185c2cc479d87961e2e268850c80df084403740898112247c3c5818f014a1e6e04e801d0f2f199c1114795822e1e3625f844a838312fc0e0478b81122da448f4789853a09e23c2c37f06fa10442a185288ef311341df467b88420df2186c3a106f90bbe2fb8376831b0f3455f4089811229441778a4d0cf61de4186882d03191de6186818105de29342d1818f149e25c42278778861b294403f882d0cf619f45ae88b31692168c30b80a1003a012c02b821d148a097c1c4830d0726136451e4783871e10ac3bec4bf08911dee0ab8ac28ef30bbc526814b00fe2a5409682e504462cf400e8b44861b0afc1c4820f06191dd6215838c831b2a8404280310282052c4f68971031a032c322476f88a204b2281c5030eb70ed4239475382ae1a3a3a4c017043907161ae81c48c8b0114322469780560202349c3c9107d0bbe349816f00fe20b40c7869705de2cf234bc82d0bc51a561188b488213042408ac115057d1a4e0b786930cfa2852349cb5f04ca01fc348c66716791a3e06580d88d0f084403a467f87921d2233ec0b1013d19ee1128237159a27b233cc0391645197e03d8af88b1f00cc2c743b387ae0eca03cc3d700f11976117876e853f14c414f455d86c6157232ac4bb15dd193e01c8b20885f1534217437586c60dd21bcc36306f10dce1b1837286ef0d8c1bb442d8a9a10b2304c54d1519154e2a585528aa3152c2a8438d86ca0e32098c07d026104a603e8128825f01f4097412d80fa04b21c2c36507090e2e1b2838a87130d941c4412b80fa04aa151c28d05450e1e1b283868c030cdc540408180f60202042c07b0109021e03d80868983055c26045bb8c1216ea2f7c6870bdd0ade34382b68023180400845ff8c0217fa2e3c6010b8d16c634885b08baf1a442eb46398cba18e215cc6950571164634a85908c4b1a5434940c78d2e031a2f0c6970bc1172634b85c88bfb19542fe458d8cfe163230dc67f0c3516be34785ae8b171a3c2c546238d1e193a291c67d0a45188633d85228bdf19e429144ed8cbe13b21dbc625076d16c631183b68b5f18841db42b78bde0ada063c5af018d16462d880c680231644008458d8b1a00422c5c58b00211d2601e837e8cdb0dac589466986d62c52202c36d08090df61b5837c86f70dac1bd438386d60e0a1c0c36b07010dfe1b5837e89bb0dac26e466586d62c7a330c2471599194e1b58a8a8c9319b43294645857e045415480d68bef18342cd45e7841a07ca26ec0490792109426e83828bcb0f2456245e381620d7425c81c503222a0c14545c381f611122dfc225159916f626a85288b5b08ec56645a586d60e7c58f45a1808a07ca2aec033046e132c2c7405580aa0afa1d9c07b076512463328500851f0e44019828f07cd0ece01583b2888718042d043b3851e01e21d6c3c915810b7e21580fb08850af60ae8aca851f18ac3e8808080f30e541f3407780ee004c03c41f986d60f2420c804906f903ae2b18472811b01345a14083874a1122033c08300ce02262f18a4480cf) (ReplayFast.packedGroup 6 0x2f1c51e465389a20e7c3294bd587a61f625e9caa303bd2f46053823f179d2f2e5228393005e031c5e58245047e27b45e48a149797031c5e58a15014e2f3e04e8bcd803a08725e5ca45072600bc56689ed17932a7c26582ee978f00fc1e6867a978700d4265837896b300bc1ba8b5900c12ede1c9838896b3101c5ac4bb1811603625d6c4a3034d2ce60f682b095ab031c01f867b873e19ea331c3750cc6047a48fc2c90aa120b612a80928b2308fc04a457980860f3420c84f5873e0df2063c91f018e02244da84f50282050c0a889711642293227ac0c70072247c2c8803100a602042d48b8b105a15e452683ab09ea02822bcc0cb018e00e42bc482d8b2202240638039039e014c4b88ad502fe046c1d5864f105a2e0256ac591123e00c456a80810b462a542d585dd0b22247c50a8229018e00c40298089136a20b459c800f081a293a416c0c700a60eac01c811b00ea20b406489b696f70f3c286457982c615e259cc039023610741d5807501ba07fc58ac29d03b52b5606381f380a607ca27ac0c700a620b40c984f5136e03ec03a482f82462ec2415cb83010d1f4e09982228b2327b42c880c70d3b00ec029866984222b522c8c3ab018d0fee2158384843719a459c81e901b5047e251811e83e702b404e412f96e22a82063c8b30436031c5898a3c818f07cc45983fb018e29141b5891f005602244da81510102168c30b882d009a04bc210804701960e045e384c314a216440138057057e0474223842b149e0f6c1c6463581f601743e94591923e00ac04489b502a22f0a27ac089136a06040d284a3149d04be0268365123e00ac04489b502a202042d18a950b561774231807b12e205fc2288421008e2f1c1c08a51098608dc214858b025e07245aa44298182003c06f829d03c5086e522891f03e602244da88b3018e0fec2148a3d0056054404085a70c1e0ddc1ba840906c616742d1861700f620ac026808d043601840e8812501fa1642214c4291489115e07d81a48853247c0158089136a054404085a70b3a168c30b804d00c203ec210844708560e2a0f9c91f116600ac04489b507f6054404085a70c1e167441689ed105e28f40f98013003a015c5228393011a0ddc0ff84c3172507ce4f6882f147a22cc58981f314890e7607d839c83e727b448f882f147a0d8c1fd8089136a22cc0228429019600ac0a880810b4e183c1bb84c306ea1024092859d0b46185c063807b10560134046806103fe03f422b8a5109ea162c0e4802703e61a7412780be88af13bc22b4429818e10a45b78a3d11662c4c063842916de28f41fd8463011205fc4b8891f116600ac4da8151010216a45c585a70c1e168c54a8375080e011431a8a4e88530fec459882f147a10a4589c393148910a62148a44905f031c210863989b219a231ac089136a128c0c2840d0c4f06942cbc0c116b10fee45980c707f62912206c18508aa04aa1fdca4d07f60e4c5d643fb949a02244da891f0cca28f41fd8afd0aba285452883cf081a050c4b8845d04822dec10e440d809a0d94015865f0102168c2d386170b3a183c030837701fa14e41c4838b07b618da1fdca4d123e20b44f683fb12e211742068141083a01140658ac301b2064c5e6440d809a0d94015865f0102101c2d3859d00c203ec0228bb687f7247c0268365005602244da807b105620bc0a1865f0102168c2d38b710c2e1674307806106ee03f429c8b1514a20e2c26283fb0c6e060c20683db0c6a189c2758596818f031c5224621823a0e722c8c58b09eb164431e845987120e2c1ed842c818f0e3c06388b3123e00ac04489b502a2020452783db163d086e22b8089136a22cc48f802b02a202042d3859d009a018407d808d0c1e0ddc1b1865f080e168c54a846300f625c40bf845108b227b457e81d1142a162c06080d90026005c0508181025a0b94120821a88b325c42288463011205fc22b88b3123e00ac4da81510102169c2ce804d00c203ec307837709860d8c32f84070b462a540228b1301b202fc00d80c10256060404d44579166247c0158089136a054404085a706c6183c1bb85a915522dc403d8a51149e128c1ed844f08e613d43134429923e0d8c04489b514a215744f680450056054404085a70b3a013403080fb0cbe101c2d18a9508c625c40bf845101b2006c060812b05cf060405040c7818e29120c1c45708b2103431c8620818f2934459891f011226d45e483cf018e05040a1897108ba032c20e8429090204fc21b840515ad031e4598bc9009a0d941c7891f005602244da807b105620bc1cf8a3d0cbe02042d185a7152a1674307808d00c20ddc16880fd0a722c54263820103a2162c1fe840d0c6a165c06385ed08b2060c173812c962b29344168b14979329341c78089136a247c4168a51179205040a1897108ba032c561841d03262f2c51e855d13da011406c8bcd823a0afa5e5c41d008e179421f80d89793247c528804d06ca0e3c0158089136a01ec415882f0102168c2d38b710c2e1674307806101fa0e7c51e865f06ee14e4262838b07f618dc20683db0c6a165c27584530c4d18de1fd842d081a18dc31e430d87960c325e3c3cb0cf52f1608e80dc978708dc06580810b56177441681c9177f078c14e80dd177b0474086c10d057d2eee268837a977300e456a4bb782c61a3a5d8c10b057d)))) (q (q (ReplayFast.packedGroup 6 0xcc1c88cd318452c2e1bb8b0b196933662ac850a97a700d45e945b5858e16d23c2c39f0f092bee0a58afa98130f5c60442ef872e0bba60fc52d0aa10a7e11c8c1e851b0a3414f410b8072042a0acc0a502b10a8e29882a298c7090c6314c33897230ca024c23b009119ee023867a863f0c7c333449189220dda5eec3d117b932761958c9c98a7010c6294383879a0e0a66bccd307cd33562618a8099a72c2c1bb4cd1879e2de2667c3ab09d133360b18b208d3f0f3c34f4ccb889e125a57acaf5093133261c7878c980f04746034c7f808a31fa069c42101a5331e1b1865e962f010c58b4b5f82c62d7a662c04d1871330e1eb839518c132361e18c8c95db00e45764cc1905e01d265fcc8b160a325265ec05301562bb2347c4070d1d32ee012821c99730e4455343f5878a0fd265bc7dd00c932d61ec84a107c9329e1ec8ca69967113c2394cb186da14a2657c3d117ba05e401f80cb08ba09e406c84870a820b6c12282b0995b0e7c31d4cab805a080c6424773873613643b94ca986ca113c1ed85ae9517011c5454c4988e20f645548c4881a70f2c0694be387a22f8a09dc13b0ccd2f4e5e98376994f12941f24ca58086106462948df8452021a2b3c5550acd19de33b88de8a5f0b542974ca38ce2145a5efc53117bd32862958550993f14dc1504c9d85ae31ee2a082b095f7114463d8afb0109326e26181c0993315d4287469f8afe143a2fdc69f004d05660c785fb02b12a4605b8a90992f00e45794aaf84f62abc0424c9582a2021261fc249187d19a601d8668974700c45d14c938b7e2a82648c56f0a51323e20e844a8afb15f42944c8d895e0fc25fcc203045209ea152c0c301ca04aa107c16117f107be152820f03dd32260208c8882fb05f41e8803f04920252645c4a707d1322612b8094990b01341ca8c8500f101de10b8076972b2e542394c87823601da425c01310953216522806299070e5403c8a4501192a4601b8a9082e309240b8808e9903054c5704c7f855a07ba63ec24315990cd60b683550669042e064810b01b931ee0a5812a98f32aac04241b5814206d404e4c77894231d61ec83e881fb0f5c07e4c73807a0e02151c2c9054531c6176821e8ee70f043b94c6f89a60f4c12d850c98db0d1413d4c6b88a2051c0954c6982a6128c22780ea98cf00bc1cb837498cb00cc1ba479f87861e7a631c1cd05da0882630c04d0711317e1188aa08a030ec411b8500965b08c45964c5d89760fda62dc4d30a15316625d844a98af12ec1f8484788e6211c3264c55819e1012609cafb010128f62ba850a856b304c0424107879e28f207fc107056a03fa629c3cd06f92f8e0b38be28b8710ac2e1438380860e0a59ccb3900c1314608d844a989f2a1c2204c4d809a0e4c03045df8042005c06e42098412177c2a84c4b839a07da624c62f07c9311e0a18bfa988b0e5c1f24c43808a037401081f4988308cc043452f8a5e154261fc3d102fa02523aac75707c21d5261ec56f0b110bbe01782ef1871015602a802698772c2c1f24c39872e00bc0304c378492022261ac033154130ce0ba8c318aee120a2ecc7d10c560f9a2e0c5d90b812a8e55181e4838300cc0e040f581ea009a617c41d090530b66168a1b0466279a616c22d045227ca615c5770b1130a61dd8508923f14c448f466f8d0a19ba613c3ab089130960198b0106e9308e1eb83e698430eec04a80170441307e0a48084983b011406b458f86c6163a60bc407182d306e28983e8983313cc2d74c1787d614041c784c3070130560ad8c0498272aac23845b1889e0f642d84c118b4e1f44307862b06ea0f942038489893e120e24183bb0911303e09d8222981b00cc5e445ff8bfe1932605cb0507d130261c88a50980f0a9c06b4c058776300e1768c01827e00841104bff809a0e1a5fec14b17f700cc0404bf981960bb409f45b5854616d4081419b8a5a153a082c0e5033604125fbc39107c92fd61b183970b1d14d629a82cd17e70c041504bf18266199a5f7c4bf08892fb61d8862d07cd2fae28980788bcf0f141f740498092073426c85e697d300c411b8aa087c712841f14be7942a01e24f6c15113da294251ec4b114792f960268bb681fb013401783630b3618643158061070e0f9407e84a5033e020432f85a70c6e183c29c83768bc705bc2f14be388ba12025f0c05706b12f7e2a88adf068d2f7601f817901292f6e0a0847297b3057c5614bd797962c145284bcb80562f260a880809743156424f847e967329141f24b1389b21a4a56ac04909b20e0a528c4a707c929162218632947b15cc23f4a158c3618b24f6cb05010125c65828aa0818f0f5c5d04089818e2f64063808907a629441e68a3d148a2cc44f68bd10a222852044cad5147a2c4c063808902822ae40538a15007e02541128ad5147a00bc5a7824d13da25c45284a4f8a8a2ce22f2c43f0bc90226063808917b1293606482be936b047406c49718996080c459c3770c2618542ee844303be1f66006806281130224063803f179602645284511872600bc5e44089818e00fc5ed8a5107a6022445980a30fb102260638bdb14a20f4c0bc8a4d17ae291404489b5149e128c0af897108a200fc0178393049a024c0538a150cc227b454f859b0c1a17ac1bb8473098615642884bdb818e2f2c5eccb8911652f2e5e58bd7818e) (q (ReplayFast.packedGroup 6 0x6c009801d0096015c5668223044a090c14b8067057e0f9c315862d0c1a16740618c671872101c1ce40c38c622c94315860d05ca06040e7885d18da030c0ff82a910aa174c09984c306e6037a691c13102ce348c48c8869121624dc697c3d71a5b2a7c695c5991a4f185c6304d23923204c447d80bf02ce2b3404e8243009624dc0338943071228546534131971204c2490c0210182205208cc1191a4d04c60988931026234844828d2302ce2a9c30984cb006a182c54a85dd0ffe0d8c49d83db07562482694ca9518d51a1e01d83ab0d0d348e0988b89127933be2658bd2892300d4265822b09212dfe1eb83d9145523a614a80dc82632e240984777828e06920d0c66b18d504c60b3813111f60684307862d194e250a0d0c1a10b6b014c05044f7936e34720d0c16702623484485803506ea101c49b88fb07ae250c2528ca70c520eac3118053013a201447d8d25042e01b424688e916fe04e6215844682530fec22340c3868a18cc2ea862b0bf219ac0a28129061e068c18580c30a6e16d2098c167026223b469088fd099600d419989168263059c2898d2307ae348409888eb02722a9a098c053014206040b38d2307ae144c677862b0c1a2a9c69087f70c52188c3188b250cd60d8c1d586a111b601f408d8bb90c9e07fc69483b5034209ec11284f7043e0ddc1728005026106863bb81a109322422694c7f7091a236c16689089a4f0aa460e4d2580a63472691c51302ce348434e890299830eac6604d2180a6347a625c1cd1895347e1088d1d87562ee2644c62900021f1a09cc60f0c5a33ba079c0f30271312e1218c7e97db061413c4ad9891a2d7a34ecaa7006a132c115860f17da12421b9c40706e5176e1218c4a84f30514570416795b21a7413c81670c222aa430586230c26346c16d8b310bba0e3c2ed8393005e271c53789ff099608ac10181df0392088c10e8249011231a45368d190ccd176e46288891132233c01a84cb04560f6c5aa8877030a11542ed8bb3919a128c24c45db883a176a5aac165011231a468c88cc95e706140a382e50edd2b6634e82791a291a765c48279127609e449887ff127a059c3058a950c2617741c7836307b61a7448280350996248649082b70d422392490c93d1226241411587ff00a60ed45b681810d4223945dc81ff03be003c0e4881596aa04c2350cb6d00a62c8c0c9825f136e0bb41118017198109e60b3860f0c5a0e5c1c8827919ee232c45285130cd331d446444b788a2347213ccb890722059c307862d06de2b9449b89110a2631d449a416782ce09e43ff84b70a4f1fb41c98838896f0e3c02980a3006e2bca13cc38f072e0e443f5852706de014c3fe8843014600dc5d98b2f0422205426f84cb0d41059e0b386691a2a09e416dca710726234213ccd1b071e0dbc5988279096e0e4c56c8889119e21dc01a8bc3099608ac1ed818508aa101c2ed88cd0946051c16d808918d2190c3d7c62309310b6e01f8455030a05dc16d86510931176e01f88cf0bb6222225bc9c7118a29bc4c089ff005e06145e184cb0456101c01f87af14da128c0a3892102ee12da490c18505b617340d280fb01b2111c06480cd08651ebe01f822b0996176e0c28bdd02f209240448145068a0b6c2e68ae10346127c49042db8cd6175c214840c84f3346c1b785db07262b644448bc30996101c01f80cb02be09e406c82db17c623340b2808919c631ec0a985630f5d176e4e388c514de27fc01782031786132c115840717c629b413c829d03ca176c5548c6902ca02225b3c3d116cd2f660af80cb00820ab464480d7023a2f6268ec14708e1346e4538393144d346620e8cae97b30eec2468bd89a2b218c1c989308cd32e241c78167127a014c33489051a2a2f0a68bc82f0895345602980a1080e193c08d8d1399c2111a591c053014208740c980171645344612b8c7e9843127c628469d871e1a720b3c391072e0dbc6108ad119ee232c4528cfd1192144c2528c750c52188c0b38d0f10e9059e0b38b31112d059e2898c750c5625ac2f58bc3099608ac20385070ab205944588c69118e0f440b3845d090d30865c48391071e0dbc5728937126a244428983d9094a31d431486231842238c687c18508aa1262610c05316da064c33c4b7396e612025bfc18508aa125a0b2c24905da05946028c2116fe025225bc08918d212dc6404d0d8196058460e4b5b89622d6a15bc07d056d2f8e2588be29a170bb40ca4d09804e341e1118b6d027304e40ca4d0582a6128c63484b715c12dce5ad856f0f712d6e2428b5b0905212e0258b731095340e0a78155139d34061dd850e99ff1144227887a8f6b044c3da4cfd87ae0f644644975816225d267dc03319f325c41f34cf7872e0e444434cf584a61a7a2dbc151023d0cce6698ca6859b0f6415bc4550b5d080607d81ff00c90786228844f1315040e1788185081a33cc0d381a5001e030c1728555066e0ba41a082cd066617d414e85b70bde0adc08184c704020782679c455030a04b223bc47308ee0ebc1b883e499e326740a5894499df0e441f34ced83021262675c4bb07dd33a622e820e95db014c0558aec98eb129463a4ce78c5631da625c045055a312a672cc0b0101338e2a282b095672c74559440f881e121a670c0f7057d337e0c98a8306b20a1266ec57506a6142c271828499b7) (ReplayFast.packedGroup 6 0x2e7c032406f821e01ba061c0ab00a60484037406582ce04c4061830b0bfe019451989a916622784553861115520514517810318d228c2081c089020605944b4410381122a9c3088aa91716182c54a86130bba2084412802f08a2051c51884a30cc630dc239840b081215640814145946627844118a31028a25a40b287a3195d0516553860b152a184c2ee84cb005e00fc5ee8179044a30dc0a2840d083a10a2032c5ff00ca1f644e940e18192009a032c5ff005e019432e8b3114120384044822f068a057c5038c6902a6158c682864b0cc606142fe840712ba1e24189415f81120d1401f841d02f234644ae815f0b36167c3358b8b0341038632e8a09103200bc0be8a07094603842cd859f0c1a2e2c1ba840702ca35344ae80fb030a1dda070c4a30cba2064017816512ba06140a380e10cc603ec2038d4c834306140a282570819057e1a2818508aa05140af80fb01b6036414e80c10256171454a85fd0b960c4c57085590911057e0c280610346002c2e6866b081903860a38061034a002c0d085cc80cb00bc53e81a91416080c01f80e114f6128c0328089068a054c33184070b2e2634065815f01b203ec2e84597894606145f685cd0b9e19ac2ce8b4718d501960708a7b00ca05944c6406582ee128c01f802f030a051c331840700ca166c2cf866b1716189c63540658406213c03280fb1a99038601f8203005e10740bc8be3131a061422a817d01120d140a280e10b36167c3358b8b0256095e2cb81a281c3019403180fb001a002c07085c1081906a6017804116ce29ec251825701120d140a98663080e17dc4c680cb02be036407d81a90b9a173c306859d16b2013453845f7805e2fb42e685cf0cd618342ce840d06ee002c5794257909e00bc5ec82570bee2634305800b030a34a23eccb310cba266a2fbc02f04ae17dc031806103fe03ec0bb82ad1a22008460e465d805e2a9c265822b040618545e984430fb117fe32e80350bfd197632e88cf07b6231232ec65d0c222aa43058623152a184c2ee88d1114e22244678b311132132c1158b5510ee061422a8bb3007e05e40be841d011210a40a2840c8cbb234455385ff96622262185c0c3061624ec1ed89308617030c489813110c623d4017893d017e059c49d830b0c16184430a86171552110c699806303fe080c482893117fe10ac2ff893918d2312c04445ff80c203ec69e430b818604c443181670616166430b8c6112610c2e0b380c30262218c017893d06ea101c1bb84c3154e241449d891311ea349c49c830b00c2018c07d81ff18860a7415680890cba0d142b18c6902a617fc1894d2782ce030c0988863005e24f41ba840706ee130c5538905017e0c2c3ff806100c603ec0ff8c4305522b645b6809d18db015c0ca430b809a24c2061c13102ce030c1858c6d1a5e2dfc6a889a71662264c5538d270c1535465bf8b311a8e294465389e5145628d455384cb009a182c17786171a9f03ec5ff842b1a7b107469e4d478c561834553839d13bd34be185888118da2cc4448803509960ccc4554c6d861626bc4568a2d0c62214e6538a3886172cc41858d2f10a61a7463689989a7b12c42224d2f90a60c2c59889cd1a5e268258dc0cb03292bce03184c31a6d214e1858b3110a634f434e851315e62fac58d8a0095e70c2c59888531a7a18ac33585eb0d3a18c45018a0118d227ac1248165043e2bcc4ad4d3d9a8e329c69e8a769a9b00fc0bb8d4b81b603641538a4c9a8f00bc316859d0c52188c6a38203153e018c53a804b094e29dc1ec8d49889e34ee67680a090a72cc418588530d3a34ec5f58ca7140534ee185862b0c1a319c20386330baa214c34e8b310c62280c5ee8be3094a09244ad8bed13d52df630b8d3890a72cc41858d3b194e283c429840718ce18542218a9f14ed214e65383d114ee214c0bc83d716fa311269dc02f0c5618b431985d70c1a16742ea8c67080e34ec101806500c603ec00680e197ba05e411280e09a772f745f1824912c227cc69d8a0e9a8f18a430b8d409a8b080c6a04d43998a01941018a049a8334e45024d3f97fe170c6624d3d981229fa5b9c41d09622dca69dc4a517d934e61eb8c6096fb127c5b9430b8616223c598869d10fd1f2e14687ca8bf31284446430b96620c2c289869d0bf218ac2f5896b16fa226c2538503112619ac1248165043a087c69c886c96fb1a742fc86330baa2f7420e889d17c61294436818504f2092444945f9994e2272185cd23113e00d431586330cd617e430685d506ea101c5be88d5094e00fc69d88b9044e0d140a98c810352060407d8b9d01420b9400d8659061534ee0b2824910fa087c10e8d39828e0b9400e82e785ce1dba5bec89f006a18ac30683750c52188c5be83d711952df62038be317ba0f441248667173a2df446b8181089a129424c425786ee130c1ba840704ad34de0ff8b378082091459b4503845e158c0a9850284af010412b8177055a34d606f802103ed34ce025809c9a47329c46b40c3818623b4098885b02ce24441eb839d194e245a061c0c31a4604c40b3869d10b202fc04e89030036004c00e804b17d6088c10e862b0c5a097c306859d06422d6234ec5130d3934c626185da8187348c09881670186215c4798c6d97d618c61eb839d9a4e18a21b9c2ad1885030e09880bf1a46144c0b3809d16da))) (q (q (ReplayFast.packedGroup 6 0xaf60a6806500fa0c2c2df80331542168c3e886170c5634e453b8cb514ea073426082bc86171fd446585bf07ae00cc5508c250b46101c155c61702e30e14215810917dd0536032807d00fe02fc0b882ab029a08945e7414d80662a842d187d10c2e18ac6a08afd02990aae465888f113e0f5c1148b09094a235a12bc2d7057d05c603e80650b7e00cc55085a30fa2185c31581711a7205360a689cc82e3348c447410399f60f6453b407d973e019403e81710066157408189df134e16fc55087d10c56059e6538a2a82070f5c2ae81030756059c112825682cf15742c78b090986059c4c984a513c9095e56688111646255a081c55d024a095c081855d006601ec1b18143010207042d184c309e20b340b389e484af04942ae83d700f60a3c0a181038206264a0b8c033135e05c40a0814302a225b45908a36838f26bc019817181021f44315885280fb0194019807d0aba144c1188c5f0b1e1f44261862b18460f9c1ec8a0302cf0eac10884e880fb0194019807d139a053431587d102232e8c55085bf140901f6088806500fe0f5c1d5816700fa1a840b5c2970532088a03ec95512c22644114807c82cf014c01d811b00ca01fc5b683d7039a2b340818225032630945848d09080e127c1b68afe82b300ec54c411180ca00cc03f8b6d022227340a180810fa218ac0a6cca714ed044609283d70756065408880f7088e1124203849f18763192081c1cd057901f62528b0880cb019403e80a5169a01940d4807c811f0a9c06d407d80fa023c0328b9f1a29023e047806516d2059a047c06502ce029403e808f169a063c4058191014a042404e8171097e0d6c00e81c717e2088a047c167007e0564032816700fa0534017808f08a2029404e801b05562c74084816b01b2035c2038257054e040c1ba42ab852a045c0b580d6829b023c22880a503222e2404e87ed00362acc084816b01b2035c322840704ae0a9c44c8bc30207071c0448611093e05342b18b76811f2d4451788450212040c466802f16a221140528191013a006c0b580d901ae023c3228407053a089450383750996080c551415982ce00fc032816716d201940b3807d0322213c5198b1d014a05ac08b8b5114f605644c6884f17120274468801b01b2035c322825705b20a9c50581c70112080c21c814d0f0d059e03e8065127a244c0b38013013a02ac185416780fa0aac032893d1226059c431809d003a24ec04f8181031e239422a8423120a2a9c115820319de182c0078a951029108e03282ab013e063c04e801d057b088c2dd821c855701f4032893d1226059c43187ff06de197448284230036007c02b8097055619744828125173a16ec56642ab91ca0af41ea83bf08be14a415f847d09ae0aaa2ddc2430ccd108e03e8065127a244c0b3830b90c6197448287ff014206440d981af055311f41548b2a855f108c15780dc835306a400e8159014a0c2a248c63100f101f6032848900f90aa615482e28913029404e809f002600740c7830b82e21e5a12bc29505ae2aca117c22f0ac6141a0d4c0a50139059e1d58cbc820702945d7407d80ca01f41cb839106de0e3c56887fd00ef02ac090807680fb040c032816700fa245412b84bf1222245c1858cb480fb246412b81a9122201f4214c60b07c7185c661407d922e244412b84b3005e1fe46338377080e13c403e88dd031e057415e8483076f033c648407d86c601f422a82b7076e166430d848884af0f5c48841a9922218c41f3407780ee2d720b3c10300ca2e7c42d413182de0362081c3e30352012c009801b0206019409881670d3a144c01783e70c5618b42f5860d0b3a319c0318c39080e081c07d8257085224cc250844f0b7603642b18bda8853019408181310922059a12bc9350a260f9c315860d18ce18b42ce86290c2e065c5ff842904ad06a61f181a88b77240c48e8597822e05b415680da8353040c032813102ce06a428983e70c561834633869d0922101c33589331206113c04e80a1159606bc0228181031e036449088e28923144c1f3862b0c1a319c203862d0b3a18a430b848997fe331421580fb17dd10a6073840b8c8216ec080416782ce2502162c39d1969059e0b383d7126d059e4a18cb5073a24da098c10300ca059c09883e300961a7428983e70c520b143e38902858b00bc28983e70c5a1674315860d06ee130c00d801d10960514121879682630b14098869d0a260f9c3188902858b0b141f1c3d907ae24d2185c6290c56183463384070c5a167430b8d3e858b06a428983e70c56183463384070c52185c33584b3014202745658181031e06bc162830b11c50c4e49080d88617011406c845512410b165ff842b088906a628981a884af2ffc66280e70c1106a61f386290c2e318449a4167896620144a183d902ce006c02b8145126e0d6c2c485770cce04241628acd12162a7c2cd85990c1a185c6338bff080e05f62158bee82cf12cc050809d031e06cc0afc5890aee1a42081c10310d2057c34e885882bf040c434851300ca0dbc0af83d510ca05f4025886107ae219c0b381a18f8e18a20bec86709420734566822301422b2c0da82430276063c42e83bf10aa053435c416787b20f8a0afc10300ca05bc08b8045083a036406d801b05521f845954145831e0af2098c51307620f642488908821f0eac67084488207) (ReplayFast.packedGroup 6 0x19403b806b00fe1fb4111821d04be0afc1538317023a0b8a091c06500d60b32079c06500ee01ac03f80bf024603cc0f78393107206ba079c12300ee01ac04780650066317c2d3860f00fe02fc07983931072027400d801d00ae0b6c2618379080e0afc022862085b701145c940f380ee01ac04780650066317c2d3860f00fe03cc2618379080e0b3400d80570fda011456681ed178a0afa166c07f04ef02fc04e412380ee01ac04780650066317c2d3859d00fe02fc118858f0986048c0ff81ef1a662d0a0f7c07f017e1fb40d7c09d00ae11f20bac3db056d048e02280bf013a042e00e805703ea0a545c740f3808a02fc3f6809d003a015c5c9408f80d601dc03282db011e2342062c089039a045c022816d055a07bc52680d6811f29c457e8a0b009a00cc2df8c93184a169c203859d0c1e02340308377163e07fc07d84c306e6019a035cb9f00d501f60a18c13022101ae08d807d00ee0194029868713362e8c03e807700ca01ac02989d10d0e266c26583ab101e08c4019807f0b56168c2d385dd152a183c1bc840701421a840c0894f08aa248401c8d1d01ba07fc20d407d8b6a046c0298687011e0194019806b18be169c3078077018a0de4203807d00a60eac0c98039019623a433c407d98be014c2d186230b561774118807f007234740ff807d151e07940e4829d01ba042c683407d80a61a1c0c083ab13fe257403e83db08aa128c09c849680fb0eac03e8a06818b0eac0198c5f0b462a542d58b250462014c1b184cb0992131440c89ff102e206c1ed8d1d0c9e07fc246895d0286044467982b7018a13ac27885ef04ee09ec2fa833d068a0ba2047c5b50236014c3438065006601ac62f85a70c1e16ac2ee823100ee282401c8d1d09962f0c0ff8a8f03ca101c0e4829d044603cc06e407d8962048a035c07714e201f41ed83ab011e046c03280771a42282c03f8b6d13a62e8c2d18a950452213c029809d00d634940ff8217151e12340078111131901ae4e98ba30b522aa42d18a950b561774114884f0066130c1b884e90b6e07fc10b806b14f612344c681110182003c20e8b1501b9023e03280771a42282c5d185a70c1e08a40198363184a0ddc2638539098601fc5b689d31a42282c5d185a3109e214442684e9042e023a0afc32f04bd023e246808e8223050c206408f931a2a540a1840d056e33cc1fe855709d901f653e807780fa0e5c1c8808f114a023c03e8391071e207c03b806500fa0e440478a2d0222207c1c7803306c6269c55085a30b4e16a43078aa902be0f841ef8a2b1a42277c5e1840702ea28a42588d1682eb01ec0a8844f183211ca0afc06500fa0e4404789a7006628b40888aa10fa218ac63a8a2a822308dc2e6408f80fa0e441cb808f0a26232c03e838f15da0194019807d0722023c28981110b522aa42d18623071e0f7c1f0807f14ee2db44e6818102be048c2588a750b6e2e9c665415f908620ba091cae9184d023e032803300fa0e5c1c78391011e2e7c4658c5f0fa218ac3f5807f119233f463b83e9118e127c091801b00ae05141ad815e8247027405081b3035e30f4575844a811f048c03e8065011e0e5c1c8803318be1f44315866919ed048e02980650066023c62f87d10c56169c307807d07220e3c6908175101a26644e58bc307b2101c1f4849f0142112c220812319c105d669080650066023c62f87d10c56169c30785ab163201f41c8838f18ea280c2658bc30a02101c61083e88207046c647408f80fa0e440328033011e08941148b64811f2a843e8862b139a31d453b407d80ca01f4081808f07d605d416683848403112c10084e8859b15740198b7f059a13f41bb860b07c61732166cc2500662a842d18bf509e201ec1b18b1f161216bc232807b06c6168c019881f145228ac166896702ba05141db8c10870b16ec4558b7f114a00cc03d83630b1e2a8458484f10b4616bc30b848b070905d6032807d02060fac2e2855d02ea12442e645cf87c618a22e6c5bf13bd171603e810300ca0fac45285c5046e08e444888a11a62336a2e2c0330b8325c461145bb844a108e11b8acd11210fae1f583d714590fae4568a2d02ce10a458f85bf13ce20fc15ec3e30b31059e0198aa1029b0f8c2d1408f820601f4032814d011e1574019816709fa0ddc307860d0c5a16fc448899313be302407e41678066059c55041c787ae2c7a0b3c7d10c562dfc0e38b1f02ce269a0e3c881194e22aa047c8ad145a209c4d783d7038e2f5c0a0814f028628dc50d896d15b2107408e808e829b05342ae82bd1122277c03c83d71a8d0af62df817580662a843e8862b16fe0f9a0a6c8ad092228b2081c0650206144c0198c5f0fa218ac1f58231184a0f9c59684671846101c0a683d90ab2127c0338a7302ea120a0a6c065020601f403f80bf0a2600cc62f87d10c560fac1188c2507ce2cb42338c23080e0f642ac849f00ce29cc2418589065a1d62081c06500fa053415e80330206108c2dd85ab0b46169c3e885dd0c2e1674307862b1a86319407d84071a82351457e82291686003453b81db196a0a7453a816f01b516ee550826704e609c461683550f9a13943dd442380fe232c44f83d70452309458488d7080e128446a8c3304be2cf410e866700420512081c4230922281411481028847232c44f8c23160a2e8a185c1490259)) (q (ReplayFast.packedGroup 6 0x18de2158404854f00ac1568045009a023403081ff01f62d2c63f410d856e008400b80df01b20a9c0864635805e0e4c55087d101f9105e06784168aaf155c2d3462789b218861cf84e88c2712c420640e981d218da308c7490701182620385ff87960e7c5dd45f787a620b218fc377063e130c192850a863f0ddc1ba84c3080e142c18f80de8beb0f3c1208b788bdf02d42e8c3a5191905a622e81691805173601e83a11979171e120821e8b8b00c462045bb8b8e195a2d0c239046e27a22abc60f06f114e625384a111f111de0a88476892f00cc306849706ed14466718c7b0a1510062008c0889e3107408344ed8eaa1d6225ec2ad097904b60968151028621e225ec045097913ae275814902aa263a275c97702962952061c0c312ee053c4aa44c9865e0372154c16d05511316262814f02aa275a262c9bb02a2295225ec37706ea130c2038d34892f130c285449187ae2fda23ec3cf0a16340423e848489170f5c241c63118890a961528101820216cc569845888fb050464d4321880e130c2d3859d064111de0a1898e88e7032c0ab80d688cb275c0a5895488af336423b412d95e2222a070c1c901c102b6056858f0986115c0964287893e0eac62840ad825a085411280ad050d115e10a8cce8837058456140bd817a0ea410a8c86881b0d4c6154401960a30321fec21506a60b321f5c14f02a222d2096c12d076f02d419e4385847a31c2085c04502150dce54184e8867b0e9462e4257852a095a190c3a502bd07be143809d00ae2a0a0d7cb9b043904b60d7812d05b622240f783210b5a2262190c033154e18545b88087029e050c0a8808910ee33a446641ef825a06bc112823704722264044820d061d06be0d781ef0aba04b401981af154227fc58f83db141106be0d7855d025a00cc112823901120c840ff820d13fe04742cd87d118e202040a1895c864304b411c80890617089418741c78c2e168a0d7c5ad025a0b6c2ae899a825b04b40e3855d035e00cc55087d10c56329c2d6889c838f04b40e3428f861608720e3c5ad05b6157443f41af844a06bc5668239046e089403d8893112e0f5c638886d0286070427e828e835f08dc16d85ad10fd04b6096855d00662a840e383210fa218ac65381af14050c86019812d1542071c2ae82db0b5a26620d7cbf5098608340d7412d8b5a08e42ae8321067a04b44f5433d87ae01341ce81c70922311434b84fd033e0bba096c2250aba0874638821f003a256c17280a1028606040e0869709fa168c3e88a950c5604b41d783e6864308942ae82db133201340e38697043a050401080171986186430f860d08862d62187c35305090c2e111823d0ccd0826169820885b72d1400e8357052e088a166c23d05090ade11e821c855f083462542a9897a2c3a11dc16f00d5080622788b6832306442c441ef841a163c26181af839a08ec2d04191830614f4274418389be13a20bac2ad1a19057e25d820082b3014c0578158828b060422b41318cce2e72095c203196e2e8a079c4a3196501be02980ab00dd03160b18482818705240a189ba80ef05ec618406788a2060a032c0f300ee019c4118a3300ca030c1128237047203144f040c381e601dc0338a3300ca030c4f0855d173e346a061c06500ee019c0798a270186346c45380331542048e58f83db146103ce03b8067146601940798225046e2b344f040f381e601940198aa10b4e167403b8067104628cc00e804b00ae014c68d88a70b1e15745a184c313c207fc16d40f380ca01fc5b6818100ee019c51980331542169c30785a3152a16ac2ee89a910462084412809d017e0eac08d8d1d0c9e1a1c0ff89e1091a132c5e18969151e07940a1800f039614ec57d81830255023e0648b1a80d712cc617406780ce03cc032808f046201dc0198c5f0b56169c2ee860f00d6045c09889ff099619741018bc303ca101c091829d0036004c06e413180ca00cc62f85a70c1e16742d1823100fe0d8c1c98511009a3094203815f028a006c009801d01ba04c45ac415f809a0e4c1d887c6828b0284504818f07b60adc4ae406b80ca00cc62f85a70c1e01ac03b807f113215745e18407022e048c00d8013003a037406c813182be0872091c117080e0e3c0da844a80cf0114079811700ca023c1188077006601fc1b78c5f0b56168c2fe86170246051400d801f00960abc09883d516762b3412183bf052e0b940448067176e29b42b181550a520c442008658828b03cc59d8297022e027405081b303220aa2091c0650066023c62f85a9155216ac2fe85a3008a03cc08b823100d601dc03d8363118a051400d8123055e0ed459d8acd04860b940448131119a158c0aa8473061e127c2c083410b1104c608b841d02610516032803318be168c54a806b00ee0d8c59d8acd048602840a282e5011206040c783b5061621da0a2c0a1119e063c0ba88768247048c4668ca9119d048e00d814510ee05d4467411d87260232079c06500d601fc05f80f3023a086417082d9013a006c009801d01ae088c10e832104bd0476032807700d6023c11880f30066317c2d3860f0b3a16ac2ee807f017e048c00d8013003a012c02b811d035e0e4c4ff84cb04062f0c02f84070c6906be0258013003601940198c5f0b4e183c2ce823100fe30945a1806116b2101c07d80dd02be1d441358758823b) (ReplayFast.packedGroup 6 0x290c27585cd117113ae1eb848314860e54015804d0ffa1a5a16fc41905bd030e06189bb0906290c2f185a509d5178e023811708421d4a061c1410906290c0cb88b70186131459a866508ba1792241c3dd106222e442189250bc626ec525840114aa120c12d45e384b620c445c83970bc6295465a86311495178e1ee80651066178a421c3dd108522de06580c290630f74407448381120e541ed89bb094a16942418a428c7702d462e444586d60f041df425b8c76290412d84450952294a222c83104b618ec520803d12460e3c4b889b903e6286445b88dd011211143e8862b19160f5c524497180a62d740558b289247096c0f98a19116e2374044897114a611143e8862b18462922222c25b03e62864222892310622e8c4f8806f137216fc64a48b78c76290412d88dd0112144c45b497184b618ec2548a408c771114491803304b623740448a4907ae0e440f98a190c76202c6128aa10b1e144c20387d10986295c540862b14a6294409089b8916f0c3452b480b80660e442e0463b888a248c12d82310452295c12389f08bef0e8c31d44db901e028c55b44459712096e46e8089116e17dc4058a5712e2248c05280a7137228644ba8a49009a0f5c12d8a5314a218b42ce84451482136c4f8898f805a080c03144db87a6136a222c8dd011229241eb89750bee25c449180a51372096c5298a510c5a1674315860d116e01340538a19005e0ddc54f8063098634dc4f8425b916e29242fb89711246029c50c880b14ae263c520844513e2096c5ee498f92e215e44914975952e22da4b8c8b711ba02244c788b70056202c52b85f712e22a844c88a53179226e40588a19045225d24c8c80b14ae0f3c45b897100562a8411289910a1e202c52b83cf106214f43c049919016295c1e78971116e00ac55082251016143452b497192e227c4405866114ad25c62d3860f0b3a22dc4b88991011a29224c8c229143222dc015880b14ae075c1bb8a9892e322dc4b8804d149125c62d3859d11ba022445b880b14ae17dc5a18203143202c44dc86691482292431ac74d0c69202e2fb88dd09de202c4918971148225de053806492e3202c5e389229017237404488b7101608c450c868712e22902405c8b7005623740448aa11522168a2fbc8b7101617da4b8c2371435202e46e808910160f3c1e983cb14a6248c520839712e228645248afd12eb19844f8497191ba02240158a05044a29244ba874d1371202e46e808914ae2644491802b12e2290454d8a19013a25dc0258aa11492168c1ca861710152a6e46e80890056317c3e8862b17d629224c8c8dd079a210c52049718d0e01922fbc8b7132217dc112879d148200bc46e808912e2143426183770c162a4630b8cc3149125c646e8089072e1e7452045f7932225c450c88b711ba02242fb892315220e5c54ccac114812a460158a0591ba022455085a30c2e0274025880b149117de4b88a19132217dc00b8255043926464b88a19116e295c5488a0492ef26444bb4a9791ba263c0444a9191ba02241cb80ad17a2248a545cbe10139286e02489f0940b19ec5204991844a08dc5588922931f0e5452449778b5a27c24b8c8dd04ca19ec5208065116e19ec5208a49088a27c455b8923088a27c426988dd01122b6c408444591ba02241eb802f072e2a7c2cd85990b3a183430b862d06ea0ddc5ff8bf7080e130c215849f1502294c6048445022e26e24b5c4c31549258610187ba92af0f5c1ca8b38923302dc1d483f29217091454848dd91ba19522f3c4bb0bcd23761e38923078a295c46e83c1148200cc1d28c5f0b4e16741188b99116e29241c9811d0b1e07fc5d448dd943202d446e8a57074a2a5a46ec8dd124623a452080ad071e3172474c39b18b9237601f8a9a8173011c05c48b5813a007400f83bf013e04ec111439987323292257c4af078610744264631872618c2429c39118c917160aa85c490a30c6411045578066155c043484f846e08c44ee40b98732108405c484d88ba058c240484b96e22f2240ac249162d0eb605283ac80d72b3c0b78815193a01aa421cbd100c920b631486231a1d209e0c28498904b101c5934099807e0262411c177157120863e8874e8a07129c2898c8b0c5617ac4b58502903f097464c40bb81760fca40dc14b0d2d1d6e04285ab0b522c64554875b0a09206640c822d045227a240cca11046627720fbc045055a07da04dc0ed01de026a3a7c14b01011d361ca83d717ad1d2e3a7874d04da1d2a40bcbe7198520560b7811717210a6e14a829b15cd20460a68b48824304841d5878c901f07cc032480d87ba0192405c3d7071120161e68aba8ffb168c2d386170b3a1fe61c38061073e10ac07d877c8fd70e7c3c647d9840602323e6c03303822a840a08c108f8f0f2c268850884c7096426982628f77144c642429985320a5c11047af8842314a11fc23f17b91e5e26c86408f131f443068443107d16e61cb85b88f0f11540c284a507b2050c34b87af0b451dde16182f30c0618023aac5370c051d461dd820e8403080445a46a182d21682343c397015919e62a2852882d308f40b444db89b62a2a334c3cb0cf5198e57b831e89e32a0427884cf899e1ee2322c391015919060238421073e0e022bec14312f90cae023817b0cca109c34983c909aa139c3dc8285090e0cac2be80cd01bd))))) (q (q (q (ReplayFast.packedGroup 6 0xabc4a787a710d6098c4a4802b0faa255411c831f15411f564a787a710d6098c3d9c6670b8d1e9e10a8d1d003a0a3a131c263055f2f4446c4263855e25141318955063e2fa2232c39512990c7e2d1861719862532131c07f055e2514016823d1582252c67a8263072e1a5c2d38b530b8e183c0108017063d098e4a887b304c6251c3d3860f0c5a11923d9c39112991e9e46c8677100e050463284070219098e46c80330cee0504131812d072e1e9c31587d10c1a2d245d18225097a33c23d3c8d904c604b41cb895108cb32d44a9426391b21e9c232895104c618ac186894b129a12443d4c4a112a5098e46c87a708ca19dc3e88ba319e20ab413147a791b219dc27787a70c561f445d18c7d19e11e9e4a888d908ca144c63b89528317084462540f98ac6211a034c069017d03960cc80e5031503d607c80f4864b0c9433347a58ab2211a3c5c40709891ad622784a1108d170e21c858887e702d41f9459b873e1d922bec02b15421f7408e44778592207a149c9ad052626aa1bcc03316020de2236c36b0772143c26f420b84360b4c105433f867e24aa063c0c708ee11b423487da88ef1f5c23587d488cb11dc2324567901e02fa28fc393015914760328a2480d301a4050433f8afa2702093c33f024d10b617d856688171aec01343f58d6a009a1d3c3cb0a910e7604488af072a28ea149c4a3094226a20a4c14f0292252a0ebc3b9077a12020b9c1fd0411031e3d287a908ce1e9a057c5630eb502ae05580af134605cc508880502e62844205890d02e6284412d80c7114202bc4d18117008e02e421087530112258c40d87d10c56332465a4173818e075c28e40af94260e7450880af02e60a4c0558053192d02be14980af142e02ac6464293873a28441c783f5074e0a4c45043f5873a284450983ab02e50e761cf80af0cca285a149c0af0526285a057c0af0112075e055833c820f212c32640af87ba02bc5088197018e041c50940c781562eba057c0af018e2282057c0af121a1d3450940c78156207401e83a300e102be05583cd116902ae06380ab01462432055ca1303ae284406383f5142e02ac05789a3080202220ebc0c7007a0fd450b881d015602bc051805313460224486815100f6284c1eb81d719160c340618cc10422276c5f485a30b52096c5548321995213cc07941d7818e0fd450b80a3121a02ac4d1862b0fa22f2464a80310b7e276a063c42d14220e7448681d70112228419086970b4e16742d18617017e00ac50980c7072a01343fc442d83ae1472190c39d03ae02fc48683f5142e05040a589630196045c59a832083af075c05c8a1083af075c05989a283af0e7448688a103ae0e4c509439d873a02a4044439d873a28441ee851c873b1ebc1d2839c87eb10b450883f50af22432216c3f5121a028c216851d82e6284a216c3f5015224321fac3f50f8a01fc05f85a5142208ec03243f5815e0fd4044440b8b4a285a11dc57304750fd650985a5015628441c883dd00fe268c05f825b09522844653862b0fa22ed44868c47199a258a1cec39f0643284c0b98a108527075c48683c70f65075e509805902e6075c3e28a1683af01640b98151181a07041908cc682e7041c04483d711420e4c1ce83e5093e0a4c0eb890d02e62074032851d15010e764508107052602241eb8393005e013431586290c5a183430b859d06ea2ffc03084b3080e170a0ebc29307ea02241c98c23052600bc0eb859b0fa218345508377044a130c27e8b7b0185075e1c9802f052605bc04483d707ca127c40e841d03ae0ddc30a8b711542089403283cf0a3a14320ebc04d072600bc03181ff00c203ec261840b0b4e2a8411281d70739102e07d83d70726186c0be8bfe87eb0e4c017804d0c5618b43e8860d0b3a2a841bb8063107e05bc08b841d044a130c0ff839d9622276a149c089142e0a4c12d42c5881610b2149c3d707260b12083c08907ae22841c989a3020e285c1ce8c08820f22844d1808907261074149890d01fa1f44623896308ba041c032429381120f5c1c98d1904b6258c252882d194d0a460178b831691026e27085830a11024e05a83f480e700dc051809280e3014c038807301362ab20f2c4cb0a3d0046148829300210776126878a80bf00b402f400783ca001c0ee483381da06521a6c34d0aa120c61268bdc902b05dc40a466f830a050c33a8c468ad718c465a4569809a255a28fc2370aad146622f85bc869b19bc28c43498ad2147c2b542b3869a0acc1a4481f8a621ff656e891e8f6b01942418abc8cbf00b41018a9c8bcb0f1c48c44eb879e2eaa262c3a518b1120e054897681770f1c05d441787a6207a1d4c45b082d05661d4815887ef02ac3da42b1849e316a10dc2d3194103f620080fc82bf0f1c0548c568187030c044815f173222e20afc0c301120e94525879f06ca295410d83ef07ee0f041e380b3148624944dd8393098a2f2c0e0865f0b4e130c203859d02bd086e06184bb0111030e2418a4301862f1c49240c39496120c52180c309d626ec10d88b90e9a169452a421b8906290c1d084a9007a01fc210811b0cda0ac40bf80d901b6006c2a2807504362e1a158c48314861084336811b074200f41eb80cb01ba15142f289f3056200c422382d9010210ac5dc85a30096185c1c645e58906290c21084d90cd913ae0618a4b0906) (q (ReplayFast.packedGroup 6 0x155417a83470aca09bc27786d903da207a0f4c6a50e1a1c8c390871f080e14bc34486830ce217a429a86f503d20b7638e84fb0e3e1b94136851683d30064011854503d2338c264846c84371c84274821b0b0e1c3210dc6cd0436160c391421b85a61c7c1b6821b0d061a342f4859505ba1c1456b86790a861bd438c83010675212e394872106e21cd2419c295101520b60b584649017150465846c18a7e32c20f6c1ed1015102e20586c0905701944874823806620aa40ec6d309f61b4235ec6dd060e1bf2205c0250032007c011840b09f61af2405c36b101519e61b682950cf11b5e36b83010da91c0e40e87028d0b0db407b843285ab0b542a846058a6e14ac37f434b859e0d2c30286850aa214ac2968736903f1c8438286f505ee11da40ec30105ea1bc216ec2cb066e0bd416e4347866e0bd41a340fd872603f240cc02f189915fe170857e867714ec15040e58676039217dc03306ed035617d80d4902b005c5ea4755875e2f92245c39109151cb617b8754821b05ac086410f842e043a34dc0250d351c9600f809c8d370a0410e45fb8e5a1c920dfc397118d06ee2fd81bb037e1a6a2fdc0250032007c01186b9037217ea362c6c706e21b120d8c1b110651cb61b8872c8e4f1ccc1b8872682e709a40b9480b8a8a137a048c3b9003202441408094862b006401180d70876037a110c3150441201e40c891b121e089c48048058da2076437e47f9872a2c1a3f5c4f319511f8e2718cc089cf0b94679426f84e609bc38f84e70da11c0e37982f70e051f76176824b18011f6e42c80ad113d1f661678c1f0faf2b7c3e547d585aa207a3a5c1bd15250c961a082750e9505660ac89ae85bb09d41a3413382660c9213ec2dd04fa0d7a3e5c339068d0b5e16b832706bd1f0654982f1051917662ec80848f772a3405042c7858e327a3dac8ed0a2623ea3d7c03104662a823d4c18116d91e9e1a2814f155d1de62d685db8cc20192157c4a1089e0f641578499030202840258389142a32d2157c649055d0fb626985da8487090c43b83ed0ef1090e121877980e604b40a7887109d7107425880768487090c275887902aa17dc4384335855a09642ba83348ee70d543bc424384861dca3bfc11708421faa121c4eb10f20554438887d0efe144c3d3886d055a090c3e587c08f4f13ac43c887d0a262e8c3e8862b18ee21ea3bfc2310ee513ae3f18141099e13ac3b9c2db10dd13ae1ee82650b4a019443944cf899e13aa3b2cc0b17451a7e62f8b051835133e2678a808c5f092c34f45f786aa15d43bc45e58f721dfa2bfc0ed057d132626480d8881f0ee412e840f0a1d15ee12c81f68adb11dc38a44db87721952232c56d1961103e2bd8cb087e700bc4594127849a087410f801d004a028409d812687070f5c1ca8a50863f12842278c48855f18bc65a429989aa2afa131c39515f107761cb8b7c824f0f4c1df40d58aaa049a020c09b04ca089447d81590186089c4d080410f6a2712020c1590186089c4d081cd013623ec0208225162e136406a838282b3026c47d826502b2019440a89c482b30f1c0548822823b05dc04a409b844a08c404d8229159a2682067c0651389026e1168229044a026c08e84d102b2134c4ca899b019e0a6456240cf8532130c13182ed08be033c09f814103b9098e26181dd0a4a050467883cf0afe1ee420741dd83820e444cc415989a6265a08ec09b044a08a411683c509a632644ca409b844a142c1128229045a15d4566899480e7026c4a3807302b225141158955023a089c20b894882b32cc408ec073044a026c4a388d9045208c4116894512aa25240e684d303ed02de126821c80e701cc4a280b71296047465688d8823b25340398945016e252c3b9894f023a21ac1ca804d00562c0c0ff8626816f253408e886b016e23640178aa10b46185c1c9804d07120f6c4a940b780e6251404d80b7048a1ed208ec073128a047448585f709b6252a08ec073128a0474039894511b208440ac894b09b20e8c2744159929a026c4a38159129e144c405415980e605644a2411d848e255205bc07318de2512039c073129e02dc4aa80bb878a1952039c0b712aa25340398395072221ac186894a80e702dc4aa807311b200c404d89471746169c2ce894d07ae183c4038b07093e1f64435830d0756252c42984071a2d01ce4a680b712aa0f4c03981dd129501ce1eb809b128e0e440398d2d10d501ce05b895507a6093403940b78176236405b811d10d6098c4a582af08ca253a157c38f079a33aa131c11d10d602dc1c9894c823b02dc1c780bb11b204744a7894d07221ebc4a5411d8176179446c40b78176236404d8947016e252c08e886b0d3a17944a7411d813619744a340b78136251c4a680b710d600b4101811d0f76253a08ec0bb11b202f605488e8816f02ec46c80bd129e02dc47440bd81762364051809b128e144c1d187648177026c4a380bb10d62d243e8862b0b4e167410180bd129604744a640bd90d602f405c894e817b026c4a3851300f2253205dc0bb0062026c4a3894d1732253c28985c08177253405d894b09960e444a7811b0f160de205dc0bb1732253a05dc94d0136251c5d1851307ae1f4431584a907d21ea44a8409b84c60e9404d80bd10d5026e4a6809312aa02e44a58393015a02ec46c4093878a024c04d83f284c7) (ReplayFast.packedGroup 6 0x640118159033906ee1378725004a006401181bd0e9606ec0ea822101bd075639281bd04de1d2c0dd802510a106ee00c802305ae0cb406f41b987721954032419d8032008c06e8b970032008c59f41598372036209ec3a500d104ce21c80d880db009400f806d044604cc050406d827a20cc0ac853f00d905662c1882d106601a41de83b90032008c2c0848101af10f406b413d86da05ac2b840d5900a1cca04ac73b0e2e09d4369406d8032008c06f4069803e028404a84bb0d0a1c9403484e901e20354223806d0afe16e4293409581e202541dc83ef027a162410d844a827b01a4274411d823a0e4c1c888d0823b232c1cb8a70820b26dc27440f182d60db430340958b06025403480d507720db41f780f1058605ac36085710e4e212c2fd891f07c21a2c34680890cb6165417982ff03b204f45f886c5033a2a24255826d091e2a1c37340f1906601a406a86fb06e21bdc0b586c0812b20cc07880950b0a1bca078c5850e29025606a80690b06161448f870f0e261c44344868307c219c42f482a309961452034c06902d603c2034c36d012a01a42c3810505e206ec08e87390e2a1cf439482c30a862b5c385872d02b1047608282f1023906ee08282f1012a01a42c3856d012a041429d82f1058606ec3fe87388377025408282f108ee0b0c29d82f10c060566376826d0f95041606a809500d2161c08281590e761cf438b891f0d021784377826d067209820acc587053a056438a83010976089426187250032008c0448391072e22c40dd872906f210ec5a0891c83770064011840715c5056614e801f08ee0c0418487030d662fc40504105812a01a42c383b90a1e04140ac80c3023a1ce427f86de82b30a7418386d6823b11dc04a41058e761cf438b86e1059e09cc17e8bdf06721bba034c09507720fbc2c480690e7a14c4164891f0d0617a41058025043a0a74392801900460a043a580d70e4a0a043a58019003e0a5a034c58907720fbc04a87250032007c03487310592247c34185e9020a0474140874b193e0c2435c81bb0505047639783b90a1e1b6c27f83070185041648f86830bd20b2429b820a80d3025429b80690e720b242a986830bd2082c034873901aa025416485530d16164c2c4829d077207a41c88397020a143c36e86bd0186075414688b10da208ac10a80aa820b03541cb872505021d2c35481050d9206cc1af8159089101a62c483b907de025406a87250032007c1f0825d023a022418482f7060e1afc38586df0372022c140827d017e2fc40348074823b0f842c483bd07720d4c1aa811d065a121435f846b14da273c1c9819f119a046c355411d8e4a0ee400c850f023a159a12ec0950a6e035448f86830bd20b241f081e904170bc415041e98b120ee41f780950e4a006400f808906120bdc65d82810e9607a414b86b083d30db456b85430895025606a83b906da07a4105858707de19e437e86050df21bfc1f0854f0d121a0c34586710c4a196c04a808904ba143c36a84ff05f2146c378822715ae135c505425d8e4a006400f82810e961a8c12e86af052f06e4141c08b04fa01d405f425d88d6067c2564095812a0cb418b86af0de211ac216409586aa0d4c17886fd0e4a0ee400c850f0daa159c27f80950aca0c642aa86f08417082c33c86f2841719e437f867903d20b3c295828301aa1c941b686fd0566097418287030d5e0a5c56b8ac509ae1b8c542826d0d9607f4105425d8dfa1c9412e827f015609b437142b38dfa0ee428786d509fe0c0c061428383d219e437982f109c6097637f86fd0d9609d412b86e28417082c1cb834c84af14ac16787d70aa107a633c870083b31c1c1b88708827b1adc1b886ba81e314f465840d581e203540f4858881e305ac06a870d03d21c6c38f8721059e0ee41f7802500320db400f8023196211942b8853d0a821c7437a891f0d1a165407887050dca09b43ec8a8905fe1b0c09983f481e3247c346859505e6180406180890d3a0a3206ac58504de1b9414187230e4214ac39280f10e961a9416a86810be603540ac835e81ab1c941de80250032007c01181b303721b0c1fa813d01aa199c382415986da0aec21940f18e461c84295871f03d20ee41f7871b05e20d5407886a505aa0974341850f0db2189427f815904ce28cc253834881e30a0c39187210e3e07a41dc83ef0e360ef407d843501e2086c38c847f04ae1b3423386f504d607f45148a2f0f820764105804d05dd0a0e39187210e3e07a41dc83ef0e4a1b9422481bd04361b3413581fd02d6082c02c826f017e2a4c207806484df1a6c392425d85e20b5c3ea86f484371c9414183b900da06f454980bf00ca097428741e984361c842c185870e461c3429582cf0aa21a0c34685e90b2a09bc0f482d905c21bd43528301058d09be392826504fe1b6437283030f9507a610d872503d201b42c3870d0b061c8c13782b309a60862159c71f04361c842c187230b0e1c3429582cf0aa21a0c2f4826f06761a342ca86250d1219c4392806d05ba1b64181827305660d24516851b115a0d1e2e78c08867713bc27f86d905bb07b45f986f484df1c8429582cf0aa21a2433882dd0e3d07a6390871f0436161c38682cf0b061c8c29581e90e321544344867105ba1c842c187230a56161c38682cf0aa21a342ca86830c4a0db42a18ad70e0a))) (q (ReplayFast.packedGroup 6 0x26f409f838f01de19944e440ef836603bc4cc8115026600b40dd823d139a23cc4d981550ac61ad44e541bb836623cc08a89cd01de26640dc89bd02662fa42d48aa91396113c25080eb13660c3c271864081d7055407541158372045209fc13f037216944de413f837226f40d980ef139223cc4cc8669139a04fc5f441b9836623cc077899902d60e5c2ae89cd09e227240d988f3072e06e411281ba837306cc479839701de2664099802d037206ee5a4813f8fa218ac09f41b98aba273411989b3070a0adc10f80730042005c3318bfc83672f44099417382d6095409e413381de2664016816b134e04cc1cb89bd02e623cc5d1809b0b561f4458c862b0cd2273428981b313920f2434984190986135428085070f722e8434f41b38a26067663b89ca82e704cc1cb8bc7137904ce0778999134e080c02c83dd02662734115865d137a2f1c47980bf02e5010e1e680430f0904ce0778999134e080c02c83dd026623cc05f809b02e734cc5ab4133934e194c4de83d301de266410184171366089c4b583f281df05cc3cb89bd072e04cc47980ad139a093c10680ef056105ce3cb89bd134e20343cb89bd072e04cc479809b0522130c5408797137a0e5c09988f3009e1f443158159939204fe65a89ca826731bc2d68132827b029c0f741338f2e20344de41158cd226f2077c5850509037e269857a81af07c42a3852881ab12fc0e18091814203bc08a408b8662293a036c57308fa01a61128cd50f99013e04d8c34804b0194511402389be05ac1e485bd0f721054240401f872a197a00cc01102860baa008cb0d00e5000603683b9000200442708508802320b4000ccbb09b60894008872506d6007c011813d0002297c4618cc30c321f445a4804f125d00061b5806d027a008c00f82250022009400c808b0002144c03484e509c22044048400182d601fc112801106d6035400088111146127c008872506d60a042c48cb10ade22fc25088c081ab0894036838f00221c941b588bb143a2d2401582810fa218ac52e8cb107b232d45838a5b093e30f2045c36b0046007c00887250116249c0348513014e2872034c06d00220dac012801909ca1384034408b86d601b409e8023003e004439280250032022c31486171986217c05388a30a261394270809183ea035444a408b80460f5c036838f0e4a0f941f3851302d60244045815901be127c00883bd07720dac2c2848501ae288a06fc49f00220dac2c486c11446075c06bc4a11441024624f80110e4a0dac48782810b1224b465884a10ade24aa011c22500220dac0488929027a008a048c01f0e4a013e04580d6804700441b580df1179007e00f801106d62964112806d071e1c9400c8023027a22f406f89290116013c630861f088602440b9843f02650246392808b00220dac52c804d00da0e3c0488a1f131e09144fb404f80220dac0278a5881bf00441b58a5900da0e3c5a485a30c2e3184027c3db14c5007e06f822500da0044392836b009e007c1408173093e0eac000892714ba0f6409f400180da0e3c008836b07ae0f94314861719860e2442f8001160d007e03683ab003d06666118c890b81007e0278725003e02fc25f817303660282027c0df03da01b4008836b009e056450e851309ca1b441d588bb040609144fa4159814e1c92027c725027a013c053815882e70a54405858882b30dac00888a31986186c316806d071e0044392836b014a2694028cca71445013e1eb806d071e0044392836b04ca144c39c8733102e0f9c2a5819b09ca1f9c31486810da2185c169838900a2013c05285ed110a0d0c16b8712827f127c036838f00220dac58383e5006218ac4fa87d1055a021451d80f102aa26f425c8a5a81bf00441b58a6506d6004452f8295044a01b41d588c31986186430f87d108862d24497824513fa202c1b5801114be01b41d588c3009a08941c787250032008c4c7802d144a2a840308281125e03ec2e18bb081af01b400c802301ae037a09ec3ab00d903c60a7823901090256258810280db01b4342801f014101b603680f1088e05ac012801f012a13a409e80a10fa606c209ec3bd06da007c01180a1036204fc56b85450629025600f857f014101b6078836d189d01a60fa80d513e9004603484e5033a01b40ac80690b1210fc00887110e6e1cd435386cf0dd20ce4134852b04ae07f41a5867305e20c1417a8199012a06f43848bf10d8d00460368159002214cc09e881d099613ec38986eb02e61ce209ec19d00d201b40ac8589071e0ee42848095037204f41d584b111aa0abc46b413d80d201b409e83b9033a14241d588d083430f5c0d08490837301a403683b9033a14241d588ca812b01b40ac819d00d2162421f849f071e04f41dc85090e4a0064011802f037606e41428225012a29c453b83d9160e03640458936812b01b40ac858900d204f40dd802f087e127c1c783b9033a142439280190046016c53e83db01b231840a0808b0c321efc49e405b87ae173c1f2401180da05640ce80690b1210dc21f838f077214241b086990e2e1b4c39e80950d5a1cac37782cb0a96307c29680e7067207f434082090ce62b4c2f680350996016c29088410022187c22c41bd833a01b4205419d833a06ee03681590b8601a20cec67900da01a40ac8589087e006401180dc82b303c413781bb0e4a) (q (ReplayFast.packedGroup 6 0x49207fc4ef101903961eb888511060e44322803304722204067c51319f1031e03180110082215c1ee88f109de203a008c04107ba00440de89c480230104063888503e60042064c0171981031e00880e503e601041c88cf511160abc446401187ba033c064806301ca01040dc824b00220e442ba89a5018e265c5d185ab0bba00c404d8a3d098605ac070c0010072014c68e81ff136e03840ef40118c5e0042034c3d700d2125c3158491093e11f2008c3d70022269404d89c10aea031c07f8996818f096462d401183ae031c01c811b03de124431587d10c1a2fec42981410d1e00420f7c3dd0525031e1d583d70136163c6128b090986101c24f85750b1228f419680c683af0f5c0b589ab013630945848407093e0eac68b41b987ae2204442809b072200cc583858f098606e4082c5f911150326072806311f6018c1ee8ae50082215c064824711d50326317885711e20eac01a885702d607b441784910c5618341ba8377080e130c51e81050072032426441bb849628f2072c04101ca06ec4428247138906ee07285ad037506f6407888e83770f742ed41258b8206ec11980aa81cb039409289c5008222141208114824b0494072804103de075c0de81f3111d06f60f98041110608cc1c881bc83df049407280630bea23ea092c0e5008204940f98884824b018c0728041024a07bc12088fa824b0394020812503df075c0f9839107ae0104441888b046617e458441d783e621fa092c0e500c6010442b8115842a0eac5e68bb881cb018c0728125022906f61eb81d71611049602c825e822b0394031816b022a0e4427889c4822b045466889c4822b06f408a81fd07ba049461a85a70c1e0bec2618b7b00c906e6540888e824b05ac27888fa822b264c47589a1132e026c1e783910512163a072c0630082039408a8225024a014c01c816b07ba0eac327811b175e06e42468b6a837305fc5268b80824b0f5c442885703de222a072c063022a01040dc81fd02d60f740fa80e5071e2b940188aa10b561774000811b0072014c5dc81ff024a009c0e481db053a104c06e412580420872072c1b901ca07d207fc031160e12844e140e583fa014c0b5811b0756193c3b880ff0b6617241048125091a1ec4072835f0f85082633b817f0f1d07f6119822711d907d61eb8881110a215c445822703df0e4401a85f9160d06e60dc8882822b0f5c4c988eb132e2674019809b0722045458341bd99a2030a0dcc3d711de02ac4d8803301360e446128b07080e0a1a099c82f184d018e5e88bc7171204cc02083dd110a018c032413380820f74051888500ca03be20b8126816f027402b8a8315160a2a031c815016d010607781b900c601e407780410372018c09981bd02d607bc0f8c00107920a6434941ef87ae0e542e781ee837b00b41eb839503e206f40fe823703ea2c1a0fec1bd03e20f5c1ca88f11972183c31683e503eb127c20641f1809a0e540f8881107ae23c465c860f0c5a07ba0f8c23711ee23c429c81a0837b06f440888f1085232e20dec237046a23ba031c063026606e402080ef037a23ec016804d07ae0e540f889c503ea2d2458385a30b4e127c30b859d17fe01841cf82de83eb23ec0b5822504660cac06141f191f6330c0ecc6190f12187a0dec05900c704cc0dc80ef00c6275c47d802d037a08940ec41bd87ae0e540de8b0683b323ec11980c318e201cc66181c71035018e0ec8041026606e40778063044a0f5c1ca8cc30c32186c3e8862d169207be1f281ed8a7223da031c02d009a0e5466186190c3e186c30684430c5a018c0ff82850b0a142c2618377138232d44e141b98372010402481b901de0e544cf839f0cca0abc4ce41d9958201020ebc49f00d906e60dc81d7132d06e60dc81d78b5a01020eac39500b506f625089d8837304cc0dc804101de01341ca816b11d61a1c4d08cc3034213c430c899d0fa2183434b846906e904ce5e8804181de04cc0de89af03aa23b403c81bd026601044c9880d162626920eac1bd008204cc4068579134906f6099804101de0f740de851303aa23ec13189a11626033a0eac1bd0a2604cc02080ef03ae26842bc81d483af06f4289813307ba32b406741bd81de32ac07781d9008204cc0de81d7162623aa0ecc395005606ea0ebc0ef008204cc2bc81bd83ae07540de41d7872a0f740dc81bb00ca23c20dec1d907ae0e540178cd7190a130c0ff8b37037904fe2698a808267010402cc16b09e10106077813303ae010402c88ed135e01e611b881080b300b413182030f6a3212020c05907ba02fc0268395008223b44c989af101a269403c84d9073e13a43b181ff09fa2d5a03cc02b072a01e42e083b30c5a089411c81410b3a04fa020c04103d3144c40b4041809a0e541ee88fb134201045ab81ff0c4e033a0ebc0ef02662f1c0eb41d5805a0f7410181d51909075e1ee81d700ca26920eccb31132d075e1ee881703ab144c06741bd87ba01944cb413f854e02aa099c66901de04cc4d283dd0526122a099c0ef026604fc07783950b9e32d44e181d50b4606f20eac3e301dd06f602788f88377026c2e0413f938223dc09f89aa837300ac01788f0827f053402741338ca603bc0998395027e06e42e78cb5135906e609981b3857a007a09fc9c113560af454f4133872a31bc4ce805b022b12844cf40ef8372) (ReplayFast.packedGroup 6 0x18c61f817680c710745f180e502f200fc1e881a10b222ed403141a1894a306c5d28bec82ef2ed44574119976a2302070cbe302f20f4401680e1007e16441ca8a2312ca1294653818508aa15a431580fb0cd60c4a064c0770af227ec252841d007e2ad45da8be3014e22544ac89dd17d618cc2ea8bed187e27a203bc4ef09062ad201bc0c9023205ac11f80770af220c446183ab006d01de1ca804d002205ac20e8be30af213c4535897f144a12944c7859f171612c403b8bed018503260b5811909e2032208ccab5014e05ac1ee84f100c903965da887281c300b44b040c98af227f2031c5791145016e08d80cb02c22cd2013c063020a0f74013805b07aa018c00881ad0342203c0928053014205ac07081bb01ca032460740e183e6243c0bb892c80c700440d681a1004e016c070811900c504a60258d3a80c7004403181b3094e0f5c0b5839f025221540e686190ca2219c2278d3b083e006c025805706e60e3428c86370b7907362f5886718d20e1442e4129873e004403181b3094e0f5c22881290ca2209c433412988a217ac25b8129080e217411e830f037b138c30841b3894e0f5c0d94063894e0f5c1ee82650a06306c05f80630c5619ac0de809d16da00740c0822305ca0bb442a81470edd06f613283dd017e144c1ca859a81c3046442c80e110bd06ee47080e111b506e621084468367216c47e8395070600b431485690c2e03ec1cf8bff084204e20d6c02700b600441ee81ad10ca203c082892a81cb014c07241ad872a173c04d41a1804e016c0088941034224bc00889410232041443441a1894e0f7440781d510d1038626580e0833b07cc4ee417787ae129c60d844f0c52188c4134173901e27ea0acc80f12b103d60f98a248147203c4fe405b9712004402d88430232028c5e380f48253158c5b040f5912a004407a8bd1114503d61eb822b0a26140c457817702ca092443981470f25028e008884300b604645e388c280b7210c02d8bd10022028c5e388be81470e5405180f50b3a18b45f58ca7146903d600f8bc71441028e51b801f0b3a18b41ca8ca714fd016e5e389f8804f009c0f9802701462f4400880f500b604662e7838281eb0044051802717a2129c0ea8391055e219a070c391181200d466940a3804e07cc013801102e621941ca804d014619a449540a38342129449f406390ba02ac05188fe804f009c070801100c605ac1258a3d0e92014c3f140e18022018c5c483d7061a24ac48d890f094e014c496844f014234ec0c086570baa3202031c0ef01c2018c334885f01462402070c865120e06cc48a40a38706291400f40638cd2243a02dc66910bd009e008805b07222e240318035004e302431586290c1a185c1ba840700e30f5c0b58067875620bc09440278722026c01a83910c5618a4306862306ee0dd426684c7080e175c029880110060f5c01388e700ce24fc2528d3a80c7241c2538c090c52188c1eb80531a92242201bc037014601c202dc01101de0e4403180e1094e03d402d885a81eb00d41c88c090c5618341bb84c30c661754316859d153e06ec1ee84a710ba03a63d48c8081c30e44020859d0c5a026e653893e80c721641a38906804f014c68e81ff0756193c08d80390196037406c8027053a05840e481db044a144202ac0e90b15010648a8907153e2192008c0110082221c0f9804f80820044443816b07ba013c40789bd074601544e483c901c219fa02ac0410022221c02789a7139a144c029806311e6026c02a8c5e813700c468f8998809f05ac2788063002223cc4d38041110e0c344de804f0fa218ac2d1862300a6272407a809b07be0f846a489ca81370104008888700c623cc18689bd0136269a07ac01102b1026e02780558fa218ac0ce401180aa004407a809b07ae043a08ac07b0231043e1d1821502362ee408a801b0096089459a810f028206b430c41198d6a32a42798c76821f0e8c210811b0eea111a07ac0550b5a00441cf86650136010443f8031008201540088ac1111e026c320842109c603d444182cd047a043418c821e81eb222c0aa85630d6a223204dc0630082215c0f9805580aa0044020810511010156008804100aa026c07a81058742014c32084e3177103d61eb879702d621fc018869f03e20412070c4d50f01026e008804101ea00440208055021e014c186809b1a3e268204dc16b013600c45d185ab0bba190426180e081eb04644404001800203d20c5c001165d052600081ea824b00041df40278002009a039c14b00e5046618689ae821f19a4447405580aa018c008804110ae014c476851307ae12a447b80a1030223e40f68c77089e2bd2072c217018f1234050405580c623ec031804110ae0c34008c06300820044063805501ca19141fe888481cb010400880ff110a34840318011018e010402a80ff134a144c04d83d7132e00c45d1869f0b56127c59280e503fe09ec1a085890aee270c25089c081cb004427780c70082018c02a80ff134a0f5c4cb80310d3e127c44280e5071e13a40c185250a86313a072c51301360f5c67c80310316265a02ac0e503e6348402a8391134a13bc1eb825f132e00c434f849f02d6014c050821d002e20bc0878cc080ab07cc00083d702d6049401d80ff1362269411c85130bb205040a480cb0232073402a412581fe26944cb85130062)))) (q (q (ReplayFast.packedGroup 6 0xe4401f8067003e01b401a88590b9e1fdc2788907196a242201ac027007e1fdc064401f800a019c038880d004e01641c88035019e0dd42038041014600fc433801f022e05f2051c39102d632d43148617014501061c88035019e0dd4203816b007e0f5c02082ab0b31033e1c8803f0c2a183c221862d153e010465a886680e3019c5cf802680db20340024067800a019c03680cf07ba0194081822501ca100400885f700e10396002806700da033c1ee839100ca040c11682251136039440b84e304ce09c427087bc82070e4461a87d10c56059c44d8cb51139033e00283d7072208a40338b0904c601b406780110802129446940cf800a0e445d18229184a101c2d1861702d60e44051c3d702e101c610e821f0cce0074599406d800a0e441ee806900c9019e1eb8005072200cc067836f07ba01b40388067044a08b40518b9f002210044f78c7112be050c0e084c301cb28f44f74067800a0e440b58c25186a101c2d1861700cd01c61c882291746309420385a30c2e01c2033c3d700cd01b6002839100da0394034c57300d103961eb83910066033c1b783dd014501b61eb8005072208a4584849f00da203203cc5b119cd014601e83a307920df421285e4803f0f5c00f87a117fd001603c81ef07ae0394002816b13ba13c45128be90b461f44311862b0206004402888a30222288a028c39500a1040e002816b09e2289442780c91022228a002c3d7039a00440b584f1025e0014018813302b2127c08141598d3e29aa099cba30b46188c088c16b094a12c40298037085604ca002c16b09e20f744fe81730a260f742528c750d3e18ac002866b022233340ac412f839a05ac278801107ae06cc097803104c61a7c25288c0839b2e7c1eb81b30062098c3f484f11186033c1c78117083a1e320d9c895102607d4278812e81cb01e40d98a2303de01e40d98a2102d60394064801107ae277401884a7179207342d141b383de01e407283d70416299c0298211002206cc0a884a713f600c45d1822919ca16a45c580a1030232040d3825b04da09d4125820d0f6d06ce0d98a6a842320dc064420b807e0f5c1ee8b9f002205ac252820b13f200c45d182290d3e168c2d487d101c2188c5c5862b18ea08440298d3b014200dc22a849312fa069c570819304da09d451f89b704961eda01bc037014108461d58053067e031e32780c68417082c1eb803f173e004422784a500a608241d58053192a08944038bb9041b138c51e420b87ae2e7c00881b3089e129402989fd174608262d181d58c4634ea0d9c84f0a2632fa072c1b31442228c0728a22836700fc1eb81b304c623045d187d10c5616a45548b8b0b46188c45f83dd0942113c65a8c77071e07ac00880bf02a216dc20381d516da0c945c241d584320b840ea844683d7113c25081170efa07562158494836727e444a89fb009a0e5465a81a1102d04be4fe8263118501e62d281ef00f205ac0d981d5020a04ba0e6c62300a63522097c12f00221d340e641d5835a28da097c16b035a28e41cf84a1089e075401881eb0f3a06ec112812f0c9907ae4568395008e108408b8cb50ea618ac410896c83ab19a44f341b3820a07bc03c839f03aa06cc131837f11ad06ce0b5839f03660e540268a0f09a21e74274822503fe2d5a0eac1ef00f2075401f83d707ba1284227877f00221d340a881eb174608a42d182b50c46101c2ff867b077634ec1048c6d16d9082669d820f03fb007412f821c83d705ac0d941d582d6075413181ad11a907560d68a0c836706cc44f407983aa04143bf801103d601e43a688aa83d70f5c25281eb13c622a401882370ff107ae252807b07ae1d340a8889100622fa435a81eb19c901e64f180791151075608281f50a260f5c0ea803117d21a7c3e8862b0efe00442538c7511a507560fa851304620f5c0ea889a83eb0f5c1ca802b019d07be013803f07ae07bc48087fb121e032442f83951a56007a072c39501c907be3bf802682070eac08141ed8aee1dca0f5c7eb0b45075e62a85bc83ab32fc0bb41cd8cd222b20ddc3cb09a21f1c412837a836722540d6c41f0bfd06a620f837a834318ac31687d10b3a2d241388b42833b0eec3c241778efe0042067c231019d046622784a1172a31da012ccb5004903d626e85e48137129c008403f81360f440bc80f5007e2d4404d40f5969e01fc01340e58b9e32d2064cb5d042e0fda04dc03f00fe06a401dc03b1a42009a01dc0110076129c0138b3107ae026c1c18c0914a2217c1c784d916de21a460d8b6310b5026e0088027166200ec04d80c90b5a13bc1eb83dd00ca243c2818c7d1235026e3148617004e2cc43308cc310d101d6032892e8077009c59883dd013600ec0f9821100a61984032892b09b20e8c03a409b804e2cc400888650b9e21941ca809a81c3019453440d1805e0cca03acc7300ea03442e940c98f2e009a01bc1810935009e0088027006e032400885a5125a038442f809587560252070c3950b9e329a064c0c901c212944848cb90c2a110c305861709de0e441eb83dd101e219c6a78cc481c313bc248862b0c1a32e424886290c2e0f744078cc310b103260b580c9094a13c44a140c982d60f7424580c909e2203a064c4f110d100de01b802680ef067444a406381ea230a01bc011006e01dc0648579083a00fc1eb80e10232) (q (ReplayFast.packedGroup 6 0x7c01b8b490b7e001200fc0050b5a01d401d801f11861fa40128037000a0f5c4518513007e0e3c63e88af00821f4431583e9093e23043d184a508960424008404181e20a7c00884c110e500fe01d8075003e230c4518513006e08c403b401f803e009201dc03b00ce203201dc041004b019c03a8037000a0f7401d8025019e01aa012c03b006e009401f8075000a0f5c1ee815102aa052c00888af015620a41ce896f00de013401581f5008a1dec2508cb50186117c58381a109a6045c1128c830ea607fc06b403f806e0f5c01f8395163e1a5a01fc03b004a01d401b88a3117e22bc11680850b4616a43e88623171618ac03a83d7114600fc1ee8091071e034c1f08055002207ac4604091996a2302035c66101c100ee1ee80650cc20012012c075006e001403580af019e00940a8814102960044022829b012207d408b803a804b00dc03a806b015e033c27783dd01be0e540fa86970fa218ac01240df80ea00dc4518513046202143e8862b01a731dc46040cf944207d445f40af81fe01ae002806b015e033c01b800502a2052c00880d318c625fa069c33500090246439818f012205d2057c06b000a0f7405783ed01c102be01b80330722050403a800507ae10040a580af0022089425e861508860a9c121811702e902be6128469161101ae002806b015e033e1f68a68815f00141568075006e02bc08b816d0146036c0108407019e0e5434b831f0b4e1674153825914d5033e06f88c2815f01d401b800500221d341f688c280d700dc0028391198e070420384c300d6165c008406b87ba100403580e0807705540a5803a81470ab40b68c1c80ef00dc1eb81988083010401b40759a420012037c15504b501560cb80e8807725940ba80aa806f00ec01b80050b5a01d401f805507ba01bc4158513000a00fc690881710bd01d6037880c80e31294258876680ab01bc02a803f07ba01d4497894303e61294245886880df007c01dc055032e00ea035c2591479015602a80678b5a001202ac06709de015401f83dd00ca009c0f4890e80cf001401f83dd0f2e198403a4055800a004401f83dd00ce13bc3cb805480cf0044002803f07ba019c330805480cf034c2e6886880ab01943fd806f10bd00de5898004804f1e5c002401f827e001200cc24b18e10016002801905b6009a00cc3d7003e0e4402a804d00e22fec00c848b033e34ac61c4019800a00440338005003e0e4401b80550c8a0064506856b141d015601b8005003e19140f9816b113e01ac008840109e2226a01bc01f072200cc03d83d706ca00dc2008077009a18d40ec80fd09160e1c3e8860d094a319417d883f099a074c02a859880ef001400f80370c8a07cc0b5807717f61ebc623824301460e141f540a388ba13c410780c280ef001400f8391080219140f987d10c56329c469816b09e2235a038c1dd0b4501ae16d8004803f001400f803700e201dc3a680a3029a2d2411285a500d5028e01b80770e9a001400f8071029a2d2434b80f1044a050c2d289ef18e2257a03bc01f000a00dc038807702d607cc0d6889e80ef16941eb80770146043c32084e3015e03c464a830b112502be0a8807b07ae168c2d487d119522aa431580f309e6322a051c1f3113901de0f9889a80e305ac1eb8071072a1d344fc84f113fa27ec01584a50f0e2c1c350895880e3099403b406b8f3a2832031c35700210186250844f037500d6057825a803f001400f804d072a05ac01883d706ae0184008401f80c6007c334800502ee01c40188151094e2f242d1803107ae3394311861703e60e7c0b5807b06ca02dc20f806b0c42130c2de803511ae08dc3ad84f30ac616bc100838519fd00d620f844f006a34ec215801b002606742024071800a07cc1eb88d517d2168c30b862311a612940f9816b11a60e7c05b841f00d618842de8035085601b6066867b07761012035c27f0379018e00f8031000a0f5c01b8063072a0134030cc610c32187c30d87d1088618b40408061033e0f92031c06302d600c40f988bf02a22f2425385a30b522a545c581f30482171c0d782e503021dbc0d3887306821234109828480c700c41eb8063072a1d345348237160e1294533406384ca00c40318be90b461f4431581f3117e054408a88c0806f00dc002406781622e345a9403785b6004200fc005003e08cc11b816b09e2030c3d1817b0219007e2d280311542168c30b801f02d6004400283d7006e31840188aa10fa218ac6538066806f0e5401b806783e6230201bc38f00622a842d183d7094a12c431186170f4611042158035871a012c01b401f800a0066058806a800b001400f8019007e009c01a8915007e0e445cf885b0b9e32d448b40358476203200cc06d003e006400283910082278c2008011173e22443188cb513c900660388067006a007c0028391007e00442008041115218d407e822504661f4430680ab17f60bec0a08019098630142864071800a007c01a8067008201c411985f7015501c61c883d7161201a445484a1115501a658f8c3480cf00d400f800500ce0eac0208391007e01a41128233015628f42ba84c30a1e07040a08c05003101a61c883d71612309461a849f080e168c220861707f5019e01a801f000a0e442fb81210156101c1198c2480830e440344035800a0e442ae801f06de0f7428e401f800a) (ReplayFast.packedGroup 6 0x212420f4039800a287200ac39701a1000600a8000806f1084036402d82d61eea013c22d0f4d002e330800a803729b40df8a5a803300444e3400188060004219400b8016105c093800a801b129c2fc400b8016006c4ff801b001620e4278801b0072002c4628931004e289c53682291692168c54a800d0496006410e821f13020074172814b05cd003600d8039001623144988027144e29b41148b490b522aa40448155005a00340338a58801b24c44628a27107200341c784130f2900b600588c51262289c5a485a91716271c01b8a6e801b08a45a485a70c1e16742d585dd040600b44c7812b18ca003402580fb080e076c04e80a1053a02fc0d580da804f006c0058a6d107224c401c88c506ae271c0a88bcb0b462a54120821f035e0b940c0876f004e260201bc4a300a9006e02c80390016006c44b801b0016280400d800b120600fc00d800b006e19a44fa4037801600ac1cb8a0307b2128465a8b070c56089401b87d1103631c44ad403f8056006c005803f015e033a01fc39714060f64250844f007e2f5c0c0867d002100fe1ec8af507c9006e01c800b007e00c400d88c7008a28a41018ba3045216ac2d387d10bba183c315866914b60e5c1ba812b16ae101c07d800d0096076c14e80db1596013c6538a72808b01bc539839702d60f640228061161101161198045148d018625280628037002c01c803f00d6024400d839700c200c40468203174608a40958b570b56309407d800d0096177420381db053a00e406d8acb04ed02360058a2a80c300c41ec84a1196a2c1c315803704521f4400c8bfd12cd006e005801b0cd2297200dc03f007201ac00583d90942113c00d838f011a2e8c11485a30b52188c5548061018e113c25085f71476055415a84070f2902363348a1c803712841ec803102d62c1c04689ed006e006c00840918016232400588a517461f4431585a30c4608a41ec84a1089e32d41c78091056a101c3ca80c799da2db2035c03102d6032406380cf072e0d5c00884a7179205442d487d103822aa4315824100d5033e0b5800b06ae0044253815114ba2dd43e3844d0f4902be22784a107b20994277816b001602ba064c00b1192031e132803109de05ac00583d90942113c057c35700222f24051c1510b4616a467286231552126424a85b7085e328c31f403f8072002c4998861014624d401c800b10c224441ec84a1089e00fc4938397188a18a431686230b3a04a44c7403f82d60f2c3e384d10ab200fc22784a1196a18ac2f5846f080e0e9a051c00b126624d40b583d90942113c1ab80111582249c62286290c4612640c2802711c502460a88155002217dc458408d89420f6465a8b070c5608943e8874f0f3a25e203ac385116101be5608a5a80d7130c22b40698062155c0f184070cb100de01b89df045a27aa01bc233045202aa00dc24b182a00da005c01b001601161298cdc8037006c005804182d6009e1208b53003a337c050401b8f66002e33080ef0016001400d866912760014494890510c60e4c4898a9f0b32185c013401b803600140058b891225006e5c4800b003601d4020800507561ffc02980c68083001402088f511ca11441d5805312762ee41ed84a3008a0224125820c808b061413c81d50b95010600287ff0191006e005800519a213c412687fe801700e402c800b000a006c4d488a70cd2287c1c9807502462f2a013c3db18c1006e0b584f1000a002c4538669143e01d400d89e1032e009c1198040804f07641c9802b009a01ec1b28c350afa30942d3820508121674307881905f607442c680e30201006e0228393032e0134002811700d202240aa8bfb198e168c2d3840708122a5430b859d0ea6023440c875512d20b44152400b8016016403a400b801619a4002801b00d600140138197000a01bc116804080d3134c034406f872601340198aa1184a15f42d185a70812081c30b859d07120e2c40c83db01ce0b12034c259014600840fb401b801619a4037816b00fe02fc005800516da027400d801300ae0afc0ca802700d208b40448161180d01a61c980050afa0a4403481ff09860f6c0858a08804f198444c400b800a19a40488ba30b4e16742d18617004e045c00588bd009a263c1c780af003a015c10e82230496199c25f835b02ae063c0e140af836a298c1ed8aee8017001433480910016007402b821d0446092c3338157031e0d6c06a400b95fa045c5d185a30c46185c114800501422ccc0c088cf10ee078457d83db001612743c18388812320d457e87ec804f01fc05f8ba30b522e2c3348005013a007404889bf02a208741118b6d04962fc43a380270e85024600e8ba30b522e2c03f800515fa222410e8b6d049606040448c810946233a03bcc95186a26fa01cc03900a6062c08d83ab0c9e02846708413088d01d6002807501de24e203ac005108a28bc03a88cd0cc2281c57e81ad14c101d600280750cc2281a03ac005108a014c5178ba30b46188c2da80751312064c27b4075800a16d4029884502360eac3278a7919c211241ed8455093e34ea037c00500d719844fb40678f8e2dd42ac844d0c1211d2020c5f7011100fe1c781a8806f092c01b850d0077117c562403782b61f72013c9bf04ca09b45b68181175a298a002c0270009009611c82310155007e0a58242800b007c1ca83d7163e))) (q (q (ReplayFast.packedGroup 6 0x144524003800600d61ee80228007000c5e8800502d621841ab8011013633f401c807510ea22c40a8803507ba002c46583530b5a08f41668897035e07fc46480310302014427d86b480730f7400588cb04720164464403590ea052c67280310b5a225a001c04500061dfc0388035000a05ac0218934806b05ac01a84630086011c21080378c8219ec2de83bb019a1014271843106b22ef41428b35099205fa01ac44f07b20044002809b073e010c1c2891d18d2190c31180350302064c0358373085600dc2de4035873e028400980570f0a0eec1b98495083e10ac0eb4003808a1dfc008809b00e205ac00180490022026c002816b006a2f2c2d48aa902a200ac1cf803900b6211c238825b0ab2101c1a98589007e06c40ca80f7088d00fe050801d056d00d65e585a9171605441cf803f0302064c0d281a71506280c07d834109d208dc0238421011e037406c828509860cbc01a403f82a200fa001cbcb005605442d487d10c562aa42d1862300f600141ec844f0f0e16dc65380030d6a101c1c7855f0ab613cc2d7836906ce01e40c080a100260df41c083bb092a10ac2a6842f03ae18f440482b880f3113c1ec849880e31dfc008809b000a0f740058a7702d6010c22783d9000a0f7400589370056028c5e5406d816225ca035c3d90942332a02dc23900d500fe5018641046e130c28c875b083600fa02ac5ad120501165e8806f008a16b41ee800b000a297c00285a11476016452e4045808a014e00288ba808b05ac0318005070a29743c38978807b0014499403988a2113c4c240258062237a011c00b000300240008a33000a28b2000c001178e002401c8009004900060048045012201b40118001017e0152000c06d008a00f4011800900ca014c000400382a212941ec8cbf19ca046427c8002800300440028a1d095228a41d0842100b62ee4336896703fe130c0c280510002277a036c04500121dfc01cc065007101160118009008a15dc0328a1f079205ac349842702f6121c030c45b0b790116030803d0012008c0368a27114e26a44898a2f1796168c227802b09460544423855b017e01ec1788ca909e613e4022406d89d6019450f8053074228bc4d489130842016c5dc866d12d207fc261818500a200044f04051846e014457d406180121dfc012c065143d008e004803d00ca01b4030802300e202fc00280391222009400283d9114a004401584a5160e0e3c0fc825f09621d5a038c4a90071008e0368061000a00e44888025097210643498b13073e1e3426a825f004606dc276406180da287c03084a9017e0f2445a40618952229c5138913004a2d242d1861707b61064030406d80f201c404880ab000a01b4514407980f20234048c0051221023603c80ab00da1dfc51040798efe287a038c0ab145e244c4d4844f004a128c035406d804a016622784a100d5002602c806500520024036816b02f20f445b9406d80f201940048059007a02342898091017e01b403888f080db00f402c806500f20234048800507b2004445d84a500d90256008814f1475024600481ed0d221304004408d801202342758690811b01e402c800900ca023467480bf137e24a4044814f068a08c40b187410e8e1d1413e873f04d61d0a046c4c103da1a42045c22b0462240203cc095001301640048065005329940028a5e801301640148065001201de0028a5a801300f4014806500b2002403b8513000a0f640088503147631dc3148623000a12841ec81651a1e25e203bc489001100a60048b3100b20194004803d13ee122453089bf14b208ac1ed84a3005202241248165043e25ec17281471a1e16ec67940298ac634146348153068a060432589d51739002602c803d001200a4032806f07b2001452d88bb094201b2014c00900b200f4032802900df001449340298a260f64118800514b612842278c77197e1d9434f806b0c5600444fa802914761f4408982ad08e602140a58978801301940048059007a29844948a5907b6113c1188053173e26fc03b84a3041100260328008808b02243ac876b008a11dc340875d0be60c6c193875f0ec20cdc174400980b20f5401e88bd14b2002405f80551169002649482311692168c30b83db106a0134630838d02121e0a001c003001201e2036c02b0d3d01ae0aa8c7901d5019e227815109460ad2000cbb9023605240f38001088d01665e3877f00b10186026839f097e017e3ba844080b31e5c08280bf00aa07f404e4055813a007402b8b6d1a16088a028c00f151d013e0e38be8808b066c2a9854f123e14ac3b482c10eba022c3b6403f8ac6096a01ec03f000a00f40328a5c807b1dfc032803f008a2f1c01f803d000a28aa01ec03f007a001453b403d807a00fc0328045800a297201ec03f007a144c0b58005126a014411880bf11921d6434a85ab164a011407a8a02808b001449a83c9039e2fe412f83410aee04942c4847916b500f601f803d017e2d34022403d807e00f4022c513002200145398935013608c40a88c95197e16ac3e883af07622c643158c17056900fe01f806514c500fe2d28bc70efe24ec5188a7d007e1e5c504403f94de29e44e88231192a169c2ce85ab0bba00fc4678203009a263c02f838f01f6011c32084210986111c547800703920a7400080dc807f212401e8053074600fc3f18380807f) (ReplayFast.packedGroup 6 0x59463e84af05da228c42f808b117e2e740c0818f006a128c03380f5010900ee04b803b117e12bc04b8095015202d4348803b117e1fa4278403b812e02540598035115e02a442f814f016a228c11688c10fd2113c2518079192a016c2ac85a911862e2c06e8c2917da00ec4394095915e025c45a83c7078a0f0c42f88c3117e025401a89730f35025607888c080d701ac4514091869e02cc154408f8f8a025a01ac0350fca02365de8413098901e664a8aab01e501663d687ab0ab213fc2c4879105ae11dc3cc402985e216243ef832d06521f243e7822b051900862038015820e16da006c08d000b001404484eb007100160468197002a000c0028779001900560468005001a00e41e48ad5011a106401c4005801600540148005011a03540a780cf032e0084258841d011a033c06c819700b2000c5de84610159008601880df0b561774046823301b2169400184cb051e006e01081c9002e006a00ac005032e005404680d909e100a6002819702f22ad40538099002b01942d28002800b023401c4003800a000c06181f3012e002c0144005883a008c00a8bd100090056011808d012e0994005801500f20d5c0148b490b46185c04a804d011e0f6c04d8c60805300a4048401581fe08dc00a409b871e02541ed84b100bd02360f9802280e7034c25180aa809705ac016c48d005900fe0f9846300722f4400580d702d603245e585a9155216dc20380f30946113c2d186230c2e2a5401f80890ac601cc0c080a1019a012c1ed8389092a0e3c5de813880e712641ed80cc807f0e1411e8103035e0b940c08cf300c601da014c08d0052030c5e88073000a2f2c2d48aa9007e023a003cbd10b5a001c0228393154d01ce5e8807301a6038c0a980e480e705540728072807f31a40318089030200fa031caa9171605ac2518c69023e0694044840701f60adc08180170bbe0c746a540398072039c04b800b00ca2f4406a82db006a0544031809a81cf00e404d802317a20354085877f00c7113c01a84a3001616b4067800d01ce00c407580870112168c1c28103152a139c03140f1894603c2085c151003e178c01a410982aa03e2082c231046e2242081c23d043d04060b5839f0b7a0dca07fc00b005101ce0a8807281fb1dd407040f581f61e2a078c44f00b5039e11b80e681d7171455580ea81d3149426f408582a2021200ac5ad0029039e2d6800c810b19d404240e5870a0222071c14702a20342021c3c90085038622f8c548127024c00540dd81ba049206fc239010d03761e2800a81b7314c23d818c8003000468140d980021fb2044c0010111035e000893c81ab000443140d3800223d2068c00111c9033e00088d0819b000453840c9800229f2063c00113a5030e0008a1e817f000449c40b7800229ea057c00114f102ae000893a814700044e8409b8002233a04bc001117902560008a5881230004530408f8002298a046c001137d01e6000883480ef00044c6407580022572037c001131501a6000898880c7000443b405580022602029c00114dd014600089fe808b0004498403d800229b201cc001119900d60008888802b00044fb401180022822006c001113100260008a06800f00044824005800224a2001c265004500061ee802303e6005400080090005000600a83dd000a09940004005806a00340b5800504a204f2002c00719fa00e4008800d006a001443088c90066129401e8ce502860e1443a403d800e00e401a8005002a232c4308011001a00f43098050807b00cc03d836302a22f2422786b51832168a003c015000e002613283dd0011003601a800d047e00f4002800d007200d4003800310c200144588011000a0f7400588cb01e216a45c580ad071e053c46484a5096201ba01ec035001a08fc0028039006a001c001816b002221d443088c919fa311c22a84a50b46188c05b8131012e34ea00dcbbd00d100360038039006a000c5e8836f07ba00541ea8005007a0494226811d0036001400688b100b6218201ec04510ca219c29c83d90079011600280ad119500f643483e50c56183455385ad0fb500e616d80358072001e0038034802b0f74005400797a200f42fa803d00060e5c0b58063000a001c53b89370f0e329c4c3862b0fa22fec0a78044800f00143438935000e005201ecbd100060e5c1ee816b001600f4343805306ae00140088a7707b22f5a029c00507ba002c3438a74807b000c01e800507ba002c0178397126a2c2c49b800789960152001c035000e000c029406b8b5a2252001c003000e1694028c005118d001e0018007178e08fc03b4007800605ac0288005000e296c0028a5d07b20f74005802b06ae00443c384a512f201ac5a48b070b520e3c5c584b1081a02540374071950616b40c1406f883a2d7c0a2844a80d7297c2d683850b41001e028800507ba002c001816b06ae00440038a7514ee1e1c02c8986800f05ac001805103e200140358a7306ae0044015839f094a0f64002883b107a011c21080cb0cf6190431c83bb098628045f482370b56168c58c85dd0c4616f45de83f918aa2cd406e842b0862058414e849b092a0afc52381e3000e06240c383b508a60b040fd81cb0be214142b0852280d700141ab801113061e1c53940518006014403740598792117409240518b4a00f2022c1690185010e213884c8073)) (q (ReplayFast.packedGroup 6 0x24000809300ee001c02a800d00060e7c03783db03e60014026807517d2168c30b816b00560a3c1c6801d002e10ac05087ef057e03b43c283c900d2008422340098022002c00880090192001c0f98005019a0f6c0078003188e168c30b8be4801f00440048007028600fc2d280b68013001c0a181f3000a004401580810b5216b400a8185001e014400680030b4a018c004400f800e050c0f98005005602042d18a95002a33cc03e800f018206142d585dd002208dc0098003008e10840f98005000e05ac015864109862efa00ac011002a000c2d28047084205ac003807f000200da00ac007001a014a009c007015a07cc002802b010216a45c585ab0bba099411b84cb03ca078c547853b00ba1ddc0d140078026001c05a81368027001c008c0b500020274636809e800f2f4416d804501560f6c000816b03e60014147801d01421fbc0ca8ce101da001c6308be5071e06e4001400780020a3c00e804501560f6c06884550016035c0f980050c3218743068649000e34ec00180730b4a02fa000c00109622f4400880b1031e05740e24011800212c41db80110086000a008c041076e004406980c7001a0062008c015076e010405580d706de0004008856f02d607cc0028529002601141d4838f07b610ac5ff86190c1a001a00ac1f3000a00bc02083b706de00040088577011215bc0b5814f0102168c30b852900260ea41c7842b015a033406483db17fd004e000856f008205ac00d807080230004258841d018900061db800b076e01b45e88013000202fc01e800d00060124004804f076e01b40098bd1000202fc0b5803d001a000c05783db03e60014026801b0202104407e400d83e6147c0024001876e01b400680a302d600641ed81f3000a01342278bd101a600ac00d8013070a022400080df02120d642d1849f0c2e16241c48ac9071e017a006c3b700da2f44009800d00e602ac5e883b700da113c00a83b702d601141ed801b03e6001432186470c46183c0038003092a040420f842b01c1003600681f3000a2f2c2d585fd0bba05441db816b00da006c009801f070a004200fc16b00360d62008c0890ac608e40b58a8303e6001401585ad00220afc00f831105ca088c0e481e30986132c3108002803f05ac14e8bbd05c5006e15d801a801b0034009401b83261eea006c3b703e60034002401598d20392009c3b700da05ac5e881f3000a035c05b80c7019203340158bcb002a01341ed85a3080e185c5f2838d005a000c21582bb01c20402006c151094600ac22780f901c9001603580050072003400987f100b6019401880610052007c02c8025010e168c54a85ab0bba00ec01c80131136132c3f888d3006a00cc0138cf305ca006c1114033802600e4032803100c200a400f8059004a021c2d585dd0076226c2658823071e001400682ed0446072402581df03fe12ec1a88190804b00e400280330282009409682ed0109009601c80130fe2001402d800c8027004c012405980ce0412012c01f00c200ec0328005001a019c03c87f31156227411884cb004a16ac2ee84bb00360874111831700b2162203cc01f00620184014803b00ca0014006803300ce113c045816b1122016c03c84cb006a021c41184a30b460e3c54a807b004e1d44675408b889e00c4030802900760194002800d006608c404385a3152a05ac02d8035094601ec01382ed02c202160658223002e26d4025407b830a33cc337892105ca03ec111821f002e132200fcc7d0009004e00681510026007a032c0310fea02340064061801a0f0432a800c802701ec01a4005801a00cc0338031000a018401d83c1088a2cf409d80a1002613d2030c00d074a019c0188005001a1a4402582bb007205ac1b78033067a131425d84410e9612d4219858901d2135c2c04059843a0c8c11140398f8a003602c80310072019c032803b0792003401a80d9006615240308ac680b3016401c407b816625ca019c03302d6023203cc0670062089403c88ad159a08a444f4079844a019c11884228067019c018803900ca00ca035c00501aa1f84046406780ce0edc01c40678bde003401a835d001a00d40588ace80b3003425980348067106401d40318176003401a80d90072133c05d800d006a05bc01c4005800a00c45e880ef115900c60198031017a00e2019c067006313bc01d8483006200e40068035013a004c5a8403189de00ec2418030800b00cc05480a5000900ce02c803301de0994035803b191a0192035c3d1075a036c01a83f10019019e1d680350732003202cc03300b2023c1d6839b000b001401a4059806603bc13285d100c900ce01c8031878e04d2014c033005600c2013c00d0052009c0af8854804f00a400680270c7621ba013c06700760164013887880b300343cf8029874a0032013c00d074a179c43e806b0052130c26584e910da07fc0138c7d10e100a600683a50976179c43e806b0462065c1218bfb0b562c641328379045e141c438855908ce00a402c406b84862fec2d48aa90b4601ec43a832110f5019e05c800c807700c405d80968063025c5e0803b012e1fa4018803500b702cc0488ab28063230c42f805b007613ac018405b846208dc0354031917e217c46084a300b621cc0a1818508aa00ec63e88950062021c2d1862309320f6c45d405b918600ec4608097070a) (ReplayFast.packedGroup 2 0x48005000e00041ff8002801305ac5de4001898a0002003c0830001001625d8000800710cc02b80f70141000601182db000a0044000800b018d00060038001000a00440b58019051e003400e800301420e7c3f78bbd0842344a002c5ad0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26667 : (runProg 6 (evenMask 217) (s26667,get4 s26667 0) p26667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h38 h55 h71 h74 h85 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u127 := (R (R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119) u120 120)
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u128 (R u127 (R u119 Z3239 119) 127) 128)
  have u111 := (R u128 (R u127 (R u119 Z3245 119) 127) 128)
  have u95 := (R u128 (R u127 (R u119 Z3246 119) 127) 128)
  have u51 := (R u115 Z2594 115)
  have u113 := (R u119 (R u116 (R u115 Z2621 115) 116) 119)
  have u99 := (R u119 (R u116 (R u115 Z2626 115) 116) 119)
  have u83 := (R u119 (R u116 (R u115 Z2627 115) 116) 119)
  have good : Claims4 f s26667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6077,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R Z7533 u99 99),Z992,Z992⟩,(R u121 Z2096 121),Z3613⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z6781,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1241,Z2377,Z3858⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z6949,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,Z1513,(R Z2776 u38 38),Z4464⟩,⟨⟨Z724,(R Z7362 u99 99),Z724,Z724⟩,Z1762,(R Z3209 u125 125),(R Z5069 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6461,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z7646,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u108 (R u74 Z2158 74) 108),Z3661⟩,⟨⟨(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),Z6818,(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103)⟩,(R Z1330 u10 10),Z2437,(R Z4028 u8 8)⟩,⟨⟨(R u108 Z609 108),Z6986,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1534,(R u57 Z2928 57),(R Z4580 u124 124)⟩,⟨⟨Z796,Z7408,Z796,Z796⟩,(R u108 Z1859 108),Z3359,(R Z5145 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6589 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1125 85),(R Z7692 u111 111),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R (R u108 Z2270 108) u124 124),Z3724⟩,⟨⟨Z406,(R Z6843 u111 111),Z406,Z406⟩,Z1394,(R u128 Z2481 128),Z4184⟩,⟨⟨Z671,Z7024,Z671,Z671⟩,Z1606,(R u121 Z2979 121),(R Z4753 u8 8)⟩,⟨⟨Z825,Z7447,Z825,Z825⟩,(R u101 Z1932 101),Z3445,(R Z5439 u120 120)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6722 u99 99),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R Z1172 u7 7) u21 21) u55 55),Z7742,(R (R (R Z1172 u7 7) u21 21) u55 55),(R (R (R Z1172 u7 7) u21 21) u55 55)⟩,(R (R Z2325 u111 111) u125 125),Z3810⟩,⟨⟨(R u74 Z511 74),Z6922,(R u74 Z511 74),(R u74 Z511 74)⟩,(R u91 Z1428 91),(R u116 (R u115 Z2676 115) 116),Z4364⟩,⟨⟨(R u74 Z703 74),Z7317,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1659,Z3176,(R (R Z4855 u8 8) u120 120)⟩,⟨⟨Z907,Z7504,Z907,Z907⟩,Z2028,Z3536,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z6257 u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1011 u52 52),(R Z7541 u111 111),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z2122,Z3620⟩,⟨⟨Z285,Z6785,Z285,Z285⟩,(R (R Z1251 u87 87) u120 120),Z2381,Z3862⟩,⟨⟨(R u74 Z592 74),(R Z6954 u111 111),(R u74 Z592 74),(R u74 Z592 74)⟩,Z1519,(R (R Z2800 u117 117) u120 120),Z4492⟩,⟨⟨Z734,Z7371,Z734,Z734⟩,(R Z1788 u51 51),(R u128 (R (R Z3316 u120 120) u124 124) 128),Z5086⟩⟩,⟨⟨⟨Z35,Z6494,Z35,Z35⟩,⟨Z1107,(R Z7654 u99 99),Z1107,Z1107⟩,(R u74 Z2162 74),Z3689⟩,⟨⟨(R u71 Z383 71),Z6823,(R u71 Z383 71),(R u71 Z383 71)⟩,(R u74 Z1347 74),(R (R Z2456 u44 44) u64 64),(R Z4108 u120 120)⟩,⟨⟨Z639,Z6993,Z639,Z639⟩,Z1538,(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R Z4612 u124 124)⟩,⟨⟨(R Z803 u8 8),Z7426,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u116 Z1863 116),Z3376,Z5155⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6610 u111 111),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1129 85),(R (R Z7700 u99 99) u111 111),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R u108 Z2274 108) u124 124),Z3746⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6851 u99 99) u111 111),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u27 Z1398 27),Z2558,(R Z4240 u120 120)⟩,⟨⟨Z679,Z7296,Z679,Z679⟩,(R Z1630 u64 64),(R Z2998 u124 124),(R Z4784 u8 8)⟩,⟨⟨Z830,(R Z7455 u99 99),Z830,Z830⟩,(R u101 Z1936 101),Z3460,(R Z5490 u120 120)⟩⟩,⟨⟨⟨Z172,Z6728,Z172,Z172⟩,⟨Z1206,Z7756,Z1206,Z1206⟩,Z2342,Z3816⟩,⟨⟨(R u27 Z528 27),Z6929,(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1469 u21 21),(R (R (R u116 Z2699 116) u120 120) u124 124),(R Z4400 u87 87)⟩,⟨⟨Z707,Z7335,Z707,Z707⟩,(R u37 (R u1 Z1678 1) 37),(R Z3182 u64 64),(R (R Z4890 u8 8) u120 120)⟩,⟨⟨Z924,Z7512,Z924,Z924⟩,(R (R Z2035 u8 8) u38 38),Z3564,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6354,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1031 116),Z7633,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u108 Z2145 108),Z3637⟩,⟨⟨(R Z295 u69 69),Z6794,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 (R u27 Z1269 27) 57),Z2391,Z3868⟩,⟨⟨(R u108 Z600 108),(R Z6973 u99 99),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1525,(R Z2804 u117 117),Z4532⟩,⟨⟨(R u71 Z755 71),(R Z7389 u111 111),(R u71 Z755 71),(R u71 Z755 71)⟩,Z1819,Z3327,Z5095⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6514 u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R Z7662 u111 111),Z1111,Z1111⟩,(R u108 Z2200 108),Z3694⟩,⟨⟨(R u71 Z387 71),(R Z6830 u99 99),(R u71 Z387 71),(R u71 Z387 71)⟩,Z1355,(R u128 (R u108 Z2473 108) 128),Z4144⟩,⟨⟨Z644,(R Z7001 u99 99),Z644,Z644⟩,Z1544,(R u57 Z2950 57),(R Z4664 u124 124)⟩,⟨⟨Z810,Z7434,Z810,Z810⟩,(R u37 Z1880 37),Z3403,Z5212⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,Z7709,Z1135,Z1135⟩,(R u37 Z2285 37),Z3752⟩,⟨⟨(R u74 Z501 74),Z6860,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u27 Z1402 27),(R u116 Z2579 116),(R Z4300 u120 120)⟩,⟨⟨Z686,Z7301,Z686,Z686⟩,(R u128 Z1645 128),(R (R Z3076 u44 44) u52 52),(R (R Z4799 u8 8) u87 87)⟩,⟨⟨Z887,(R Z7463 u111 111),Z887,Z887⟩,(R u101 Z1940 101),Z3472,(R Z5734 u120 120)⟩⟩,⟨⟨⟨Z189,Z6768,Z189,Z189⟩,⟨Z1214,(R Z7773 u99 99),Z1214,Z1214⟩,(R Z2351 u38 38),Z3829⟩,⟨⟨(R u91 Z548 91),Z6936,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1500,Z2754,Z4424⟩,⟨⟨Z711,Z7345,Z711,Z711⟩,Z1726,(R u128 Z3197 128),Z4956⟩,⟨⟨Z931,(R Z7517 u111 111),Z931,Z931⟩,(R Z2059 u103 103),Z3579,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u83 83),(R Z7638 u111 111),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R u108 Z2154 108),Z3644⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u87 87),Z6798,(R (R u71 (R Z347 u69 69) 71) u87 87),(R (R u71 (R Z347 u69 69) 71) u87 87)⟩,(R u121 (R u91 Z1295 91) 121),(R Z2406 u63 63),Z3966⟩,⟨⟨(R u74 Z605 74),Z6979,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1529,(R (R (R Z2884 u52 52) u55 55) u64 64),Z4556⟩,⟨⟨Z783,(R Z7402 u99 99),Z783,Z783⟩,(R u108 Z1855 108),Z3351,Z5120⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6570 u99 99),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1115,(R Z7679 u111 111),Z1115,Z1115⟩,(R u108 Z2260 108),Z3713⟩,⟨⟨Z394,Z6836,Z394,Z394⟩,(R u91 Z1378 91),(R u128 Z2477 128),Z4164⟩,⟨⟨Z656,Z7010,Z656,Z656⟩,(R u27 Z1558 27),(R u57 Z2954 57),(R (R Z4712 u120 120) u124 124)⟩,⟨⟨Z817,(R Z7439 u111 111),Z817,Z817⟩,(R u101 Z1890 101),Z3437,Z5325⟩⟩,⟨⟨⟨Z141,Z6717,Z141,Z141⟩,⟨Z1139,(R Z7733 u99 99),Z1139,Z1139⟩,(R u37 Z2296 37),Z3760⟩,⟨⟨(R u74 Z507 74),Z6917,(R u74 Z507 74),(R u74 Z507 74)⟩,(R u91 Z1422 91),(R u116 Z2583 116),Z4332⟩,⟨⟨Z699,Z7310,Z699,Z699⟩,(R u128 Z1650 128),Z3158,(R (R Z4809 u8 8) u120 120)⟩,⟨⟨Z898,(R Z7480 u111 111),Z898,Z898⟩,(R u37 Z1960 37),Z3491,(R Z5770 u120 120)⟩⟩,⟨⟨⟨Z193,Z6773,Z193,Z193⟩,⟨(R Z1225 u8 8),(R Z7803 u111 111),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2359,Z3837⟩,⟨⟨(R u91 Z558 91),(R Z6941 u111 111),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1509,Z2762,Z4444⟩,⟨⟨(R u74 Z715 74),(R Z7353 u99 99),(R u74 Z715 74),(R u74 Z715 74)⟩,(R Z1737 u38 38),Z3201,Z5058⟩,⟨⟨Z935,Z7525,Z935,Z935⟩,Z2064,Z3599,Z6054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6079,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1001,(R (R Z7534 u99 99) u111 111),Z1001,Z1001⟩,(R u121 Z2106 121),Z3615⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6782,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1244,Z2378,Z3859⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z6950 u99 99),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,Z1515,(R Z2777 u38 38),Z4472⟩,⟨⟨Z727,(R Z7364 u99 99),Z727,Z727⟩,Z1763,(R u128 (R u127 Z3293 127) 128),Z5071⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R Z7647 u111 111),(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117)⟩,(R u108 (R u74 Z2159 74) 108),Z3663⟩,⟨⟨(R u71 Z380 71),Z6819,(R u71 Z380 71),(R u71 Z380 71)⟩,(R Z1331 u10 10),Z2439,Z4072⟩,⟨⟨(R u108 Z611 108),(R Z6987 u111 111),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1535,(R u57 Z2929 57),Z4584⟩,⟨⟨(R Z798 u8 8),Z7423,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u116 Z1860 116),Z3372,Z5146⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6590 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1126 85),Z7694,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u108 Z2271 108),Z3742⟩,⟨⟨(R u1 Z417 1),Z6845,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1395 27),Z2541,Z4216⟩,⟨⟨Z673,(R Z7028 u111 111),Z673,Z673⟩,Z1614,(R u121 Z2980 121),(R (R Z4754 u8 8) u87 87)⟩,⟨⟨Z826,(R Z7448 u111 111),Z826,Z826⟩,(R u101 Z1933 101),Z3446,Z5454⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6723,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1174 u7 7) u21 21) u55 55),(R Z7743 u111 111),(R (R (R Z1174 u7 7) u21 21) u55 55),(R (R (R Z1174 u7 7) u21 21) u55 55)⟩,Z2329,Z3811⟩,⟨⟨(R u27 Z515 27),(R Z6923 u99 99),(R u27 Z515 27),(R u27 Z515 27)⟩,(R Z1446 u124 124),(R u116 (R u115 Z2677 115) 116),(R Z4372 u87 87)⟩,⟨⟨(R u74 Z704 74),Z7332,(R u74 Z704 74),(R u74 Z704 74)⟩,(R u37 (R u1 Z1666 1) 37),Z3178,(R Z4862 u8 8)⟩,⟨⟨Z908,Z7506,Z908,Z908⟩,(R Z2032 u38 38),Z3539,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6262,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u52 52),Z7543,(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2134,Z3632⟩,⟨⟨Z287,Z6787,Z287,Z287⟩,(R (R Z1252 u87 87) u120 120),Z2383,Z3863⟩,⟨⟨(R u74 Z593 74),Z6956,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1521,(R (R Z2801 u117 117) u120 120),(R Z4504 u124 124)⟩,⟨⟨(R Z745 u7 7),(R Z7372 u111 111),(R Z745 u7 7),(R Z745 u7 7)⟩,(R Z1789 u51 51),Z3317,(R Z5088 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z7655 u99 99) u111 111),Z1108,Z1108⟩,Z2170,Z3690⟩,⟨⟨(R u71 Z384 71),(R Z6824 u111 111),(R u71 Z384 71),(R u71 Z384 71)⟩,Z1348,(R (R Z2460 u44 44) u64 64),(R Z4112 u124 124)⟩,⟨⟨Z640,Z6995,Z640,Z640⟩,Z1539,(R u57 Z2947 57),Z4644⟩,⟨⟨Z805,Z7428,Z805,Z805⟩,(R u116 (R u108 Z1864 108) 116),Z3378,(R Z5174 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6611 u111 111),Z88,Z88⟩,⟨(R u85 Z1130 85),(R Z7702 u99 99),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R (R u108 Z2275 108) u124 124),Z3747⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6853 u99 99),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u27 Z1399 27),Z2560,Z4264⟩,⟨⟨Z680,Z7297,Z680,Z680⟩,(R Z1631 u64 64),(R u57 (R u27 Z3003 27) 57),(R (R Z4785 u8 8) u87 87)⟩,⟨⟨(R u1 Z840 1),(R (R Z7456 u99 99) u111 111),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u101 Z1937 101),Z3469,(R (R Z5503 u120 120) u124 124)⟩⟩,⟨⟨⟨Z179,Z6764,Z179,Z179⟩,⟨Z1208,(R Z7760 u111 111),Z1208,Z1208⟩,Z2345,Z3817⟩,⟨⟨(R u27 Z531 27),Z6932,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1470,(R u37 Z2708 37),(R (R Z4408 u87 87) u120 120)⟩,⟨⟨(R u74 Z708 74),Z7337,(R u74 Z708 74),(R u74 Z708 74)⟩,(R u101 (R u65 Z1692 65) 101),(R Z3184 u64 64),(R (R (R Z4898 u8 8) u120 120) u124 124)⟩,⟨⟨Z925,(R Z7513 u99 99),Z925,Z925⟩,(R (R Z2037 u8 8) u38 38),Z3566,(R Z5994 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1033 116),(R Z7634 u99 99),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u108 (R u74 Z2147 74) 108),Z3639⟩,⟨⟨(R Z296 u69 69),Z6795,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1270 27) 57),Z2395,Z3874⟩,⟨⟨(R u74 Z602 74),Z6974,(R u74 Z602 74),(R u74 Z602 74)⟩,Z1526,Z2875,(R Z4540 u120 120)⟩,⟨⟨(R u71 Z761 71),Z7399,(R u71 Z761 71),(R u71 Z761 71)⟩,Z1822,Z3337,(R Z5098 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6522,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,Z7664,Z1112,Z1112⟩,(R (R (R Z2222 u99 99) u111 111) u123 123),Z3696⟩,⟨⟨(R u71 Z388 71),Z6831,(R u71 Z388 71),(R u71 Z388 71)⟩,(R u27 Z1363 27),(R u108 Z2474 108),Z4148⟩,⟨⟨Z647,(R Z7003 u99 99),Z647,Z647⟩,Z1548,(R u57 Z2951 57),(R Z4680 u120 120)⟩,⟨⟨Z811,(R Z7435 u99 99),Z811,Z811⟩,(R u37 Z1881 37),Z3432,(R Z5218 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6678 u111 111),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1136,(R Z7718 u111 111),Z1136,Z1136⟩,(R u37 Z2290 37),Z3754⟩,⟨⟨(R u74 Z502 74),(R Z6869 u111 111),(R u74 Z502 74),(R u74 Z502 74)⟩,(R u27 Z1403 27),(R u116 Z2580 116),Z4308⟩,⟨⟨Z687,(R Z7302 u111 111),Z687,Z687⟩,(R u128 Z1647 128),(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z4802 u8 8)⟩,⟨⟨Z890,Z7465,Z890,Z890⟩,(R u101 Z1941 101),Z3473,(R Z5748 u120 120)⟩⟩,⟨⟨⟨Z190,Z6769,Z190,Z190⟩,⟨Z1216,(R (R Z7782 u99 99) u111 111),Z1216,Z1216⟩,(R Z2353 u38 38),Z3830⟩,⟨⟨(R u91 Z550 91),(R Z6937 u99 99),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1501,Z2755,Z4428⟩,⟨⟨Z712,Z7347,Z712,Z712⟩,(R Z1733 u38 38),(R u128 Z3198 128),(R Z4962 u120 120)⟩,⟨⟨Z932,Z7519,Z932,Z932⟩,(R (R Z2060 u103 103) u120 120),Z3589,(R Z6010 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6371,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u87 87),Z7640,(R (R u85 (R Z1089 u69 69) 85) u87 87),(R (R u85 (R Z1089 u69 69) 85) u87 87)⟩,(R u108 Z2155 108),Z3645⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z6800,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,(R u121 (R u91 Z1296 91) 121),(R Z2407 u63 63),(R Z3980 u8 8)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z6982,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,Z1531,(R (R Z2885 u52 52) u64 64),Z4564⟩,⟨⟨Z784,Z7403,Z784,Z784⟩,(R u116 Z1856 116),Z3352,Z5139⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6577 u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1122 85),(R Z7688 u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u108 Z2262 108),Z3716⟩,⟨⟨Z395,(R Z6839 u99 99),Z395,Z395⟩,(R u91 Z1381 91),(R u128 (R u108 Z2478 108) 128),Z4168⟩,⟨⟨Z660,(R Z7011 u111 111),Z660,Z660⟩,(R u27 Z1559 27),(R u57 Z2956 57),(R Z4716 u120 120)⟩,⟨⟨Z819,Z7441,Z819,Z819⟩,(R u101 Z1891 101),Z3439,(R Z5329 u87 87)⟩⟩,⟨⟨⟨Z149,Z6719,Z149,Z149⟩,⟨Z1140,(R Z7735 u99 99),Z1140,Z1140⟩,(R u101 Z2307 101),Z3762⟩,⟨⟨(R u74 Z508 74),Z6918,(R u74 Z508 74),(R u74 Z508 74)⟩,(R u91 Z1423 91),Z2586,Z4344⟩,⟨⟨Z700,(R Z7311 u99 99),Z700,Z700⟩,(R u128 Z1651 128),Z3166,(R Z4811 u8 8)⟩,⟨⟨Z904,Z7501,Z904,Z904⟩,(R u37 Z1969 37),Z3493,Z5772⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6774 u111 111),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1227 u8 8),Z7805,(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2368,Z3840⟩,⟨⟨Z565,Z6943,Z565,Z565⟩,Z1510,Z2764,Z4448⟩,⟨⟨(R u74 Z716 74),Z7354,(R u74 Z716 74),(R u74 Z716 74)⟩,Z1759,Z3202,Z5062⟩,⟨⟨(R u27 Z938 27),(R Z7526 u111 111),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u57 Z2067 57),Z3602,Z6062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6090,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1003,(R Z7536 u99 99),Z1003,Z1003⟩,Z2112,Z3616⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z6783,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R (R Z1249 u87 87) u120 120),Z2379,Z3860⟩,⟨⟨(R Z590 u44 44),Z6951,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1516,(R Z2778 u38 38),Z4476⟩,⟨⟨Z728,(R (R Z7365 u99 99) u111 111),Z728,Z728⟩,(R Z1786 u51 51),(R u128 (R u127 Z3294 127) 128),Z5077⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6463,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,Z7649,Z1095,Z1095⟩,Z2160,Z3665⟩,⟨⟨(R u71 Z381 71),(R Z6820 u99 99),(R u71 Z381 71),(R u71 Z381 71)⟩,Z1344,Z2444,Z4084⟩,⟨⟨Z618,Z6989,Z618,Z618⟩,Z1536,(R u121 Z2933 121),Z4596⟩,⟨⟨(R Z799 u8 8),Z7424,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u116 (R u108 Z1861 108) 116),Z3373,Z5148⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6606,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1127 85),(R Z7697 u99 99),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R (R u108 Z2272 108) u124 124),Z3743⟩,⟨⟨(R u1 Z424 1),(R Z6848 u99 99),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u27 Z1396 27),Z2547,Z4220⟩,⟨⟨Z674,Z7293,Z674,Z674⟩,Z1620,(R u121 Z2981 121),(R Z4757 u8 8)⟩,⟨⟨Z827,Z7450,Z827,Z827⟩,(R u101 Z1934 101),Z3447,(R Z5460 u120 120)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6725,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,Z7745,Z1201,Z1201⟩,Z2330,Z3813⟩,⟨⟨(R u27 Z518 27),Z6924,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1447,(R u116 (R u115 Z2683 115) 116),(R Z4384 u87 87)⟩,⟨⟨Z705,Z7333,Z705,Z705⟩,(R u37 (R u1 Z1672 1) 37),(R Z3180 u64 64),(R (R Z4864 u8 8) u120 120)⟩,⟨⟨Z909,(R Z7507 u111 111),Z909,Z909⟩,(R (R Z2033 u8 8) u38 38),Z3546,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6314 u99 99),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1028 116),Z7554,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R Z2140 u10 10) u44 44),Z3633⟩,⟨⟨Z289,(R Z6788 u111 111),Z289,Z289⟩,(R u57 (R u27 Z1258 27) 57),Z2387,Z3864⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z6971,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,Z1522,(R (R Z2802 u117 117) u120 120),Z4516⟩,⟨⟨Z751,Z7374,Z751,Z751⟩,(R Z1791 u51 51),Z3321,Z5091⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6502,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,(R Z7657 u99 99),Z1109,Z1109⟩,(R Z2193 u44 44),Z3691⟩,⟨⟨(R u71 Z385 71),Z6826,(R u71 Z385 71),(R u71 Z385 71)⟩,(R u74 Z1350 74),(R (R Z2461 u44 44) u64 64),Z4116⟩,⟨⟨Z642,(R Z6996 u111 111),Z642,Z642⟩,Z1540,(R u57 Z2948 57),Z4652⟩,⟨⟨Z806,(R Z7429 u111 111),Z806,Z806⟩,(R u37 Z1878 37),Z3380,(R Z5175 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6617,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1131 85),Z7706,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2276,Z3749⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6857,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u27 Z1400 27),Z2561,Z4276⟩,⟨⟨Z681,(R Z7298 u99 99),Z681,Z681⟩,(R Z1632 u64 64),(R u57 (R u27 Z3015 27) 57),(R Z4788 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7458 u99 99),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1938 101),Z3470,(R Z5532 u87 87)⟩⟩,⟨⟨⟨Z184,Z6765,Z184,Z184⟩,⟨Z1210,(R Z7770 u99 99),Z1210,Z1210⟩,Z2348,Z3823⟩,⟨⟨(R u91 Z544 91),Z6934,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1481 85),(R (R Z2722 u21 21) u55 55),(R (R Z4412 u87 87) u124 124)⟩,⟨⟨(R u74 Z709 74),Z7340,(R u74 Z709 74),(R u74 Z709 74)⟩,(R u101 (R u65 Z1703 65) 101),(R u128 Z3195 128),(R (R Z4899 u8 8) u120 120)⟩,⟨⟨Z927,Z7514,Z927,Z927⟩,Z2050,Z3572,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6366 u99 99),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1034 116),Z7635,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2148,Z3641⟩,⟨⟨(R Z298 u69 69),Z6796,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 (R u91 Z1284 91) 121),(R Z2403 u63 63),Z3875⟩,⟨⟨(R u74 Z603 74),Z6976,(R u74 Z603 74),(R u74 Z603 74)⟩,Z1527,(R (R (R Z2880 u52 52) u55 55) u64 64),(R Z4544 u124 124)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z7400,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1825,Z3339,(R Z5104 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6538,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R Z7673 u111 111),Z1113,Z1113⟩,(R u108 Z2253 108),Z3707⟩,⟨⟨(R u71 Z389 71),Z6833,(R u71 Z389 71),(R u71 Z389 71)⟩,(R u27 Z1365 27),(R u128 Z2475 128),Z4152⟩,⟨⟨Z648,(R (R Z7004 u99 99) u111 111),Z648,Z648⟩,Z1552,(R u57 Z2952 57),(R Z4684 u124 124)⟩,⟨⟨Z812,Z7436,Z812,Z812⟩,(R u37 Z1885 37),Z3433,(R Z5264 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,Z7720,Z1137,Z1137⟩,(R u37 Z2291 37),Z3756⟩,⟨⟨(R u74 Z504 74),Z6871,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u27 Z1404 27),(R u116 Z2581 116),Z4320⟩,⟨⟨Z691,Z7304,Z691,Z691⟩,(R u128 Z1648 128),(R u57 Z3112 57),(R Z4803 u8 8)⟩,⟨⟨Z894,(R Z7474 u111 111),Z894,Z894⟩,Z1957,Z3475,Z5754⟩⟩,⟨⟨⟨Z191,(R Z6770 u99 99),Z191,Z191⟩,⟨Z1219,(R Z7784 u99 99),Z1219,Z1219⟩,(R Z2354 u38 38),Z3833⟩,⟨⟨(R u91 Z554 91),Z6938,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1504,Z2758,Z4432⟩,⟨⟨Z713,(R Z7348 u111 111),Z713,Z713⟩,(R Z1734 u38 38),(R u128 Z3199 128),(R Z5008 u120 120)⟩,⟨⟨Z933,(R Z7522 u99 99),Z933,Z933⟩,(R (R Z2061 u103 103) u120 120),Z3593,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6450,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R Z7643 u99 99),(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117)⟩,(R u108 (R u74 Z2156 74) 108),Z3647⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R Z6801 u111 111),(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103)⟩,Z1307,(R Z2408 u63 63),(R Z4012 u8 8)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z6983 u99 99),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,Z1532,(R u57 Z2914 57),Z4568⟩,⟨⟨Z787,Z7405,Z787,Z787⟩,Z1857,Z3353,Z5140⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6579 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1123 85),Z7689,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u108 Z2264 108),Z3718⟩,⟨⟨Z398,Z6840,Z398,Z398⟩,(R u91 Z1385 91),(R u108 Z2479 108),(R Z4176 u120 120)⟩,⟨⟨(R Z666 u69 69),Z7013,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u27 Z1564 27),(R u121 Z2977 121),(R Z4724 u124 124)⟩,⟨⟨Z820,(R Z7444 u99 99),Z820,Z820⟩,(R u101 Z1898 101),Z3441,(R Z5330 u87 87)⟩⟩,⟨⟨⟨Z161,Z6720,Z161,Z161⟩,⟨Z1141,(R (R Z7736 u99 99) u111 111),Z1141,Z1141⟩,(R u101 Z2311 101),Z3763⟩,⟨⟨(R u74 Z509 74),Z6920,(R u74 Z509 74),(R u74 Z509 74)⟩,(R u91 Z1425 91),Z2587,(R Z4356 u120 120)⟩,⟨⟨Z701,Z7312,Z701,Z701⟩,(R u128 Z1652 128),Z3167,(R (R Z4834 u8 8) u120 120)⟩,⟨⟨Z905,Z7502,Z905,Z905⟩,Z2011,Z3495,(R Z5784 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6776,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1238,(R Z7809 u111 111),Z1238,Z1238⟩,Z2374,Z3841⟩,⟨⟨Z570,Z6947,Z570,Z570⟩,Z1511,Z2766,(R Z4456 u120 120)⟩,⟨⟨Z717,Z7356,Z717,Z717⟩,Z1760,Z3203,Z5065⟩,⟨⟨(R u27 Z941 27),Z7528,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u57 Z2074 57),Z3603,(R Z6066 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6234,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1006,Z7540,Z1006,Z1006⟩,Z2117,Z3619⟩,⟨⟨(R Z272 u38 38),(R Z6784 u99 99),(R Z272 u38 38),(R Z272 u38 38)⟩,(R (R Z1250 u87 87) u120 120),Z2380,Z3861⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z6953,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,Z1518,(R Z2779 u38 38),Z4480⟩,⟨⟨Z731,(R Z7367 u99 99),Z731,Z731⟩,Z1787,(R u128 (R u127 Z3300 127) 128),Z5078⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6482,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1106,(R Z7652 u99 99),Z1106,Z1106⟩,(R u74 Z2161 74),Z3670⟩,⟨⟨(R u71 Z382 71),Z6821,(R u71 Z382 71),(R u71 Z382 71)⟩,(R u74 Z1345 74),Z2450,Z4100⟩,⟨⟨Z621,(R Z6992 u99 99),Z621,Z621⟩,Z1537,(R u121 Z2934 121),(R Z4608 u120 120)⟩,⟨⟨(R Z801 u8 8),(R Z7425 u99 99),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u108 Z1862 108),Z3375,Z5150⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z6609 u111 111),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1128 85),(R Z7699 u99 99),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R (R u108 Z2273 108) u124 124),Z3745⟩,⟨⟨(R Z429 u10 10),(R Z6850 u99 99),(R Z429 u10 10),(R Z429 u10 10)⟩,(R u27 Z1397 27),Z2551,Z4232⟩,⟨⟨Z675,Z7295,Z675,Z675⟩,(R Z1628 u64 64),(R u121 Z2982 121),(R (R Z4764 u8 8) u120 120)⟩,⟨⟨Z829,(R Z7453 u99 99),Z829,Z829⟩,(R u101 Z1935 101),Z3449,Z5462⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6726 u111 111),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1205,(R Z7754 u111 111),Z1205,Z1205⟩,Z2341,Z3814⟩,⟨⟨(R u27 Z522 27),Z6926,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1463,(R u116 Z2689 116),(R Z4392 u87 87)⟩,⟨⟨Z706,(R Z7334 u99 99),Z706,Z706⟩,(R u37 (R u1 Z1677 1) 37),(R Z3181 u64 64),(R (R Z4885 u8 8) u120 120)⟩,⟨⟨Z913,Z7509,Z913,Z913⟩,(R (R Z2034 u8 8) u38 38),Z3550,Z5989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1030 116),(R Z7558 u111 111),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z2144 108),Z3635⟩,⟨⟨(R Z294 u69 69),Z6790,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 (R u27 Z1267 27) 57),Z2389,Z3866⟩,⟨⟨Z596,Z6972,Z596,Z596⟩,Z1524,(R (R Z2803 u117 117) u120 120),Z4528⟩,⟨⟨(R u71 Z752 71),Z7385,(R u71 Z752 71),(R u71 Z752 71)⟩,Z1818,Z3322,Z5092⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6503,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,Z7661,Z1110,Z1110⟩,(R Z2194 u44 44),Z3692⟩,⟨⟨(R u71 Z386 71),Z6829,(R u71 Z386 71),(R u71 Z386 71)⟩,(R u74 Z1353 74),(R u108 Z2472 108),Z4140⟩,⟨⟨Z643,Z6998,Z643,Z643⟩,Z1543,(R u57 Z2949 57),(R Z4660 u120 120)⟩,⟨⟨Z808,Z7431,Z808,Z808⟩,(R u37 Z1879 37),Z3401,Z5181⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,(R Z7707 u111 111),Z1134,Z1134⟩,(R u37 Z2278 37),Z3750⟩,⟨⟨(R u65 Z450 65),(R Z6858 u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1401 27),(R u116 Z2578 116),Z4292⟩,⟨⟨Z685,Z7299,Z685,Z685⟩,Z1644,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z4795 u8 8) u120 120)⟩,⟨⟨Z883,Z7462,Z883,Z883⟩,(R u101 Z1939 101),Z3471,(R Z5634 u120 120)⟩⟩,⟨⟨⟨Z188,Z6767,Z188,Z188⟩,⟨Z1212,(R (R Z7771 u99 99) u111 111),Z1212,Z1212⟩,(R Z2350 u38 38),Z3828⟩,⟨⟨(R u91 Z546 91),Z6935,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R Z1496 u95 95) u125 125),Z2753,(R Z4416 u87 87)⟩,⟨⟨(R u74 Z710 74),Z7343,(R u74 Z710 74),(R u74 Z710 74)⟩,Z1712,(R u128 Z3196 128),(R Z4917 u120 120)⟩,⟨⟨Z930,Z7516,Z930,Z930⟩,(R (R Z2058 u103 103) u120 120),Z3575,Z5999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6369,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1035 116),Z7637,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u74 Z2150 74),Z3642⟩,⟨⟨(R u71 Z331 71),(R Z6797 u99 99),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 (R u91 Z1293 91) 121),Z2404,Z3881⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z6977 u111 111),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,Z1528,(R (R (R Z2881 u52 52) u55 55) u64 64),Z4548⟩,⟨⟨Z777,Z7401,Z777,Z777⟩,Z1831,Z3341,(R Z5113 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6550 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z7675,Z1114,Z1114⟩,(R u108 Z2254 108),Z3708⟩,⟨⟨Z392,(R Z6834 u111 111),Z392,Z392⟩,(R u27 Z1377 27),Z2476,Z4156⟩,⟨⟨Z654,(R Z7006 u99 99),Z654,Z654⟩,(R u27 Z1554 27),(R u57 Z2953 57),Z4688⟩,⟨⟨Z814,Z7438,Z814,Z814⟩,(R (R u37 Z1888 37) u38 38),Z3434,(R Z5313 u87 87)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1138,(R Z7724 u111 111),Z1138,Z1138⟩,(R u37 Z2294 37),Z3757⟩,⟨⟨(R u74 Z506 74),(R Z6875 u111 111),(R u74 Z506 74),(R u74 Z506 74)⟩,(R u91 Z1421 91),(R u116 Z2582 116),Z4328⟩,⟨⟨(R u74 Z698 74),Z7308,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1649,(R u57 Z3123 57),(R Z4806 u8 8)⟩,⟨⟨Z896,Z7476,Z896,Z896⟩,(R u37 Z1959 37),Z3489,Z5759⟩⟩,⟨⟨⟨Z192,Z6771,Z192,Z192⟩,⟨(R Z1224 u8 8),(R (R Z7788 u99 99) u111 111),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R Z2355 u38 38),Z3835⟩,⟨⟨(R u91 Z557 91),Z6940,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1507,Z2760,Z4436⟩,⟨⟨(R u74 Z714 74),Z7350,(R u74 Z714 74),(R u74 Z714 74)⟩,(R Z1735 u38 38),(R u128 Z3200 128),(R Z5017 u120 120)⟩,⟨⟨Z934,Z7523,Z934,Z934⟩,(R (R Z2062 u103 103) u120 120),Z3598,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6458 u99 99),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),Z7644,(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117)⟩,(R u108 Z2157 108),Z3651⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),Z6803,(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103)⟩,Z1329,Z2435,(R Z4024 u8 8)⟩,⟨⟨Z608,Z6984,Z608,Z608⟩,Z1533,(R u57 Z2915 57),(R Z4576 u120 120)⟩,⟨⟨Z790,(R Z7406 u111 111),Z790,Z790⟩,(R u116 (R u108 Z1858 108) 116),Z3355,(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z6582 u99 99) u111 111),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1124 85),Z7691,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2267 108),Z3721⟩,⟨⟨Z405,Z6842,Z405,Z405⟩,(R (R (R u91 (R Z1393 u83 83) 91) u95 95) u123 123),(R u128 (R u108 Z2480 108) 128),(R Z4180 u124 124)⟩,⟨⟨(R Z669 u69 69),(R Z7022 u111 111),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u27 Z1565 27),(R u121 Z2978 121),(R Z4752 u8 8)⟩,⟨⟨Z823,Z7445,Z823,Z823⟩,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z3443,(R Z5429 u87 87)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6721,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1147,(R Z7738 u99 99),Z1147,Z1147⟩,(R u101 Z2320 101),Z3805⟩,⟨⟨(R u74 Z510 74),Z6921,(R u74 Z510 74),(R u74 Z510 74)⟩,(R u91 Z1426 91),(R Z2592 u113 113),(R Z4360 u124 124)⟩,⟨⟨(R u74 Z702 74),Z7314,(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z1653 u95 95),Z3175,(R (R Z4845 u8 8) u120 120)⟩,⟨⟨Z906,(R Z7503 u99 99),Z906,Z906⟩,Z2017,Z3512,(R (R Z5847 u120 120) u124 124)⟩⟩,⟨⟨⟨Z247,Z6779,Z247,Z247⟩,⟨Z1239,(R Z7834 u111 111),Z1239,Z1239⟩,Z2376,Z3854⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z6948,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1512,Z2768,(R Z4460 u124 124)⟩,⟨⟨Z721,Z7359,Z721,Z721⟩,Z1761,Z3204,Z5066⟩,⟨⟨Z989,(R Z7531 u99 99),Z989,Z989⟩,(R u121 Z2093 121),Z3604,Z6070⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26667 ok26667)
