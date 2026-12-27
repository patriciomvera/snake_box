import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s41109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719085) (lf 792710504794947596) (lf 57349)) (node (lf 55528894308389) (lf 878307490923020316) (lf 9445723866517553774662) (lf 55528894308389)) (node (lf 869299194036617376) (lf 7084387479601361141788) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332555800657) (lf 1466448) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 783713206178758790) (lf 3514795) (lf 8191147080333092323342) (lf 783713206178758790)) (node (lf 1417261) (lf 1008913530458210348) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 6862963506918730334248) (lf 1925327) (lf 1925327)) (node (lf 108203214782563847118569510) (lf 12013207632) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 84628054252200188107210772) (lf 3326269) (lf 720660607338283034) (lf 84628054252200188107210772)) (node (lf 106114751766697) (lf 963880284506996808) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330785941) (lf 8412724198492798189612) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980484301) (lf 120956614574106) (lf 16980484301) (lf 16980484301))) (node (node (lf 18144022454287) (lf 3178861) (lf 90165322743844) (lf 18144022454287)) (node (lf 1531963) (lf 7379562404179991855128) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 9298122889031309770816) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131061) (lf 14898937944) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204359) (lf 141304358985951) (lf 8707754992490189996044) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1144021518205829148) (lf 1071977664975962192) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 8486403079600620503068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025212065) (lf 806229005090111500) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1812111379) (lf 3375385) (lf 999877188910710798) (lf 1812111379)) (node (lf 3020201997) (lf 1008913530592428078) (lf 3020201997) (lf 3020201997)) (node (lf 7315628109) (lf 9297996775047603634216) (lf 7315628109) (lf 7315628109)) (node (lf 57731273498665) (lf 90169349013516) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10404369013426366930962) (lf 3162443) (lf 891797393983979546) (lf 10404369013426366930962)) (node (lf 828761849185206420) (lf 1117009265149542484) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568553951430) (lf 8412724199592309817390) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114718439) (lf 130852622024736) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014032031887) (lf 3506547) (lf 1044931877553078320) (lf 105014032031887)) (node (lf 8389091357) (lf 9150593950447406153752) (lf 8389091357) (lf 8389091357)) (node (lf 123709890928797) (lf 9371972920119112007752) (lf 123709890928797) (lf 123709890928797)) (node (lf 9298276040562678857908) (lf 140753058660456) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630814725) (lf 70927023611969) (lf 8707854071681992327180) (lf 4630814725)) (node (lf 15503515811) (lf 1135014319085289502) (lf 9445732885811436437596) (lf 15503515811)) (node (lf 44535120453701) (lf 8486529180390187106332) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162520133) (lf 135800021352474) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 83418980840616371656237060) (lf 3211553) (lf 693635712381304852) (lf 83418980840616371656237060)) (node (lf 4228259887) (lf 1035935128759353396) (lf 4228259887) (lf 4228259887)) (node (lf 6375989263) (lf 6862999537914772619308) (lf 6375989263) (lf 6375989263)) (node (lf 15638241481) (lf 96766553096206) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944730714125) (lf 3424599) (lf 738678304382681120) (lf 15944730714125)) (node (lf 2023609) (lf 1117015865977405536) (lf 2023609) (lf 2023609)) (node (lf 66526963769429) (lf 9298023806540972556346) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248919729) (lf 11811881008) (lf 17248919729) (lf 17248919729))) (node (node (lf 4362346525) (lf 3441023) (lf 108857020432452) (lf 4362346525)) (node (lf 4362592315) (lf 7379454319987958022172) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701855) (lf 9298194964217533874272) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445145505848) (lf 6493920523659648335884) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1171595) (lf 17249067201) (lf 8559982882616152113166) (lf 1171595)) (node (lf 101716705222821) (lf 1035935127954047016) (lf 101716705222821) (lf 101716705222821)) (node (lf 745549) (lf 9297933719155262193694) (lf 745549) (lf 745549)) (node (lf 134706081112293) (lf 135801497747504) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5838675991) (lf 3440943) (lf 81369766592532) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 1116994971498381370) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 9371810775139363586092) (lf 6107603027) (lf 6107603027)) (node (lf 16846282987) (lf 108861583835156) (lf 16846282987) (lf 16846282987))) (node (node (lf 88521223397525) (lf 3375457) (lf 8707755003485306273824) (lf 88521223397525)) (node (lf 4362543129) (lf 1144050657881211000) (lf 4362543129) (lf 4362543129)) (node (lf 6107586587) (lf 8412724206189379584058) (lf 6107586587) (lf 6107586587)) (node (lf 2007267) (lf 13288210502) (lf 2007267) (lf 2007267))) (node (node (lf 123708011454617) (lf 1026904287253135384) (lf 1153049056546455620) (lf 123708011454617)) (node (lf 17114325179) (lf 8486276978811053899804) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194702) (lf 12013797408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816747) (lf 6493974566855176880140) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 155655) (lf 9445872513900345131228) (lf 8707655913298387664908) (lf 155655)) (node (lf 88255274414894044026257412) (lf 954870333855924252) (lf 8707908146763358076998) (lf 88255274414894044026257412)) (node (lf 9445602264933327044768) (lf 8412553052910864777244) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332555735073) (lf 14764703795) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7600842271574514024582) (lf 3195149) (lf 78070694838286) (lf 7600842271574514024582)) (node (lf 7315267629) (lf 1116987274916986924) (lf 7315267629) (lf 7315267629)) (node (lf 1925339) (lf 9297933724652820332584) (lf 1925339) (lf 1925339)) (node (lf 128108608413863) (lf 129754385449040) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 101715631349909) (lf 3522881) (lf 8707583863400931000346) (lf 101715631349909)) (node (lf 864788446912544936) (lf 1035937878545055816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364884) (lf 8486529189186280128556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104127393965) (lf 130852219371546) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86440483642843358226989070) (lf 3309933) (lf 90165859713060) (lf 86440483642843358226989070)) (node (lf 137451705688242) (lf 7896107267041817853976) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332555767837) (lf 8265096218100487585864) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852564533) (lf 17180917848) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 140203773386943) (lf 990868890010124300) (lf 1335435)) (node (lf 8412526040113556504708) (lf 878300893987373086) (lf 1071978764487606352) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 8265096193911231774748) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709958095008) (lf 1112485874379390988) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10403111059) (lf 3490073) (lf 1152999578523009038) (lf 10403111059)) (node (lf 97318390243469) (lf 1116999921649516590) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 9150485872852442087464) (lf 14832738445) (lf 14832738445)) (node (lf 66527500738633) (lf 9395896332) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 120407194837147) (lf 3293515) (lf 999883785980477466) (lf 120407194837147)) (node (lf 1098977826827436180) (lf 1008923977362178134) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 7379535397975390371892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 131407411994799) (lf 108862657576996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7010483411371519295630) (lf 3424633) (lf 8560181059691454447664) (lf 7010483411371519295630)) (node (lf 4362444829) (lf 7379409283991684235292) (lf 4362444829) (lf 4362444829)) (node (lf 139103053717661) (lf 9372081006510169096264) (lf 139103053717661) (lf 139103053717661)) (node (lf 974935) (lf 5460875833932270125068) (lf 974935) (lf 974935)))) (node (node (node (lf 1105927) (lf 70926620958785) (lf 9445795892225754628108) (lf 1105927)) (node (lf 8486285992611741450374) (lf 878297596123529256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 9150620974244193681436) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930430971941) (lf 1112485875721568288) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 99516071190661) (lf 3326245) (lf 8117288049742616723476) (lf 99516071190661)) (node (lf 61026184060943) (lf 864793392365174842) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 9297969755648862617644) (lf 13893165199) (lf 13893165199)) (node (lf 16712016041) (lf 9530179598) (lf 16712016041) (lf 16712016041))) (node (node (lf 51129237069837) (lf 3227993) (lf 792721500716531744) (lf 51129237069837)) (node (lf 1564839) (lf 1035953267949748324) (lf 1564839) (lf 1564839)) (node (lf 66526426865689) (lf 8486403096093294919738) (lf 66526426865689) (lf 66526426865689)) (node (lf 130857723297968) (lf 129754184122416) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 53330676293657) (lf 3309953) (lf 5906235460) (lf 53330676293657)) (node (lf 4228341807) (lf 8486258964412544385052) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 12013633548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933496) (lf 8117234002149041668108) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9887797121271134789636) (lf 141304224751809) (lf 8117288046444081840142) (lf 9887797121271134789636)) (node (lf 828759099802173604) (lf 1144021519011135528) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 8264979101420431556638) (lf 876623) (lf 876623)) (node (lf 1099008067021611234) (lf 5369266227) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10268893319) (lf 3506485) (lf 1062930883168206868) (lf 10268893319)) (node (lf 3288719405) (lf 1144021520219095098) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 8412616112101741101100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68726792429613) (lf 122055723565076) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 121506572230805) (lf 3539297) (lf 1044923081460154400) (lf 121506572230805)) (node (lf 8120639513) (lf 7084252369413516525592) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 9371954898024021098554) (lf 14832853203) (lf 14832853203)) (node (lf 2023603) (lf 127556637229126) (lf 2023603) (lf 2023603))) (node (node (lf 1008911880453079192) (lf 1135014318682636312) (lf 1044943972181082182) (lf 1008911880453079192)) (node (lf 1581121) (lf 6862972507520915324956) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 12013830180) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846119099) (lf 8117288045344570212364) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 548899) (lf 1139548161054703836) (lf 990868890010025996) (lf 548899)) (node (lf 125906229436579) (lf 1026906486276390940) (lf 120952453791824) (lf 125906229436579)) (node (lf 581699) (lf 9371783744745506291740) (lf 581699) (lf 581699)) (node (lf 70925010280481) (lf 14899634270) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 3288604687) (lf 3326221) (lf 1071934784022282254) (lf 3288604687)) (node (lf 368653) (lf 1144021519279570988) (lf 368653) (lf 368653)) (node (lf 1679437) (lf 8486285992607378423848) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 135805524607064) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 101165338640532) (lf 3227973) (lf 792718201376342042) (lf 101165338640532)) (node (lf 1532083) (lf 1135017070347386952) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 9298276000423524368428) (lf 1761367) (lf 1761367)) (node (lf 69826438291503) (lf 10737975328) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521357615247) (lf 3260783) (lf 1071946878650286116) (lf 88521357615247)) (node (lf 4362559533) (lf 9298059816646293913624) (lf 4362559533) (lf 4362559533)) (node (lf 105180088500219139439820828) (lf 9150548940839411433544) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16712114389) (lf 130856648556636) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597603) (lf 9445881518900173848766) (lf 1071933684510752780) (lf 1597603)) (node (lf 2751782919) (lf 900827138461597726) (lf 1153051255569743952) (lf 2751782919)) (node (lf 113812943986823) (lf 9371900838335818137628) (lf 113812943986823) (lf 113812943986823)) (node (lf 140752589652128) (lf 1112511163147206668) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 29139004497941) (lf 3244315) (lf 8560280120191559106574) (lf 29139004497941)) (node (lf 96768634421388) (lf 878304193998700596) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465223) (lf 9298167911833444024360) (lf 5436465223) (lf 5436465223)) (node (lf 13282196222757368004680) (lf 127552744914956) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 8043618172539944263818) (lf 3244369) (lf 1153006175592775706) (lf 8043618172539944263818)) (node (lf 516135) (lf 1117010364661170262) (lf 516135) (lf 516135)) (node (lf 48934106603545) (lf 9297996781644673400884) (lf 48934106603545) (lf 48934106603545)) (node (lf 16040960233) (lf 122056797306916) (lf 16040960233) (lf 16040960233))) (node (node (lf 1318945) (lf 3539321) (lf 999895880608383024) (lf 1318945)) (node (lf 8389042221) (lf 8412426952121298173980) (lf 8389042221) (lf 8389042221)) (node (lf 9298167940976811344028) (lf 9150593983432754987092) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023639) (lf 7305550241306580729868) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4764917767) (lf 14167680481138641207360) (lf 666610814739972110) (lf 4764917767)) (node (lf 89464347826477860678582308) (lf 900827139132686376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333745221) (lf 9372080982320913285148) (lf 57730333745221) (lf 57730333745221)) (node (lf 64328208785445) (lf 1112510064977739808) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7822122132367603810436) (lf 3457321) (lf 738671708118220820) (lf 7822122132367603810436)) (node (lf 105015240155279) (lf 954865384912748602) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998018190) (lf 8264979109117012951084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1925227) (lf 129751902421006) (lf 1925227) (lf 1925227))) (node (node (lf 51129505521685) (lf 3244381) (lf 8707655924293503942688) (lf 51129505521685)) (node (lf 2023591) (lf 1135032459752079460) (lf 2023591) (lf 2023591)) (node (lf 66526426767385) (lf 8412670162993851039802) (lf 66526426767385) (lf 66526426767385)) (node (lf 958563) (lf 655428) (lf 958563) (lf 958563))) (node (node (lf 106113677910173) (lf 878296495538143256) (lf 129749620490308) (lf 106113677910173)) (node (lf 8523341871) (lf 6420241642551826022428) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 9530433550) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615707) (lf 693631313797922828) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 918828891447050372) (lf 17249018081) (lf 738668408778031118) (lf 918828891447050372)) (node (lf 1044936280432255142) (lf 878304193461829676) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12175328519692063703106) (lf 9298023791147809767454) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 1099008066820260004) (lf 135804450734148) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10671546503) (lf 3424567) (lf 990873288056635412) (lf 10671546503)) (node (lf 3288703017) (lf 1008913531800387648) (lf 3288703017) (lf 3288703017)) (node (lf 51133264076821) (lf 9371846803936382615596) (lf 51133264076821) (lf 51133264076821)) (node (lf 13429788191944845393964) (lf 140747421515796) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 121506840682637) (lf 3457381) (lf 1062937480238137376) (lf 121506840682637)) (node (lf 16711622837) (lf 6641602569237720039448) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 9371972912422530613306) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 720976) (lf 1859795) (lf 1859795))) (node (node (lf 319523) (lf 878294296783290396) (lf 990900775847395398) (lf 319523)) (node (lf 96718788228421268019740704) (lf 9150368772665060474908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332690051153) (lf 557107) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658067565) (lf 8781370831999322030092) (lf 8658067565) (lf 8658067565))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747998) (lf 891789697402585100) (lf 1204357)) (node (lf 125906229469349) (lf 1116978478823964700) (lf 140746079010896) (lf 125906229469349)) (node (lf 55531042054213) (lf 9298023790048298139676) (lf 55531042054213) (lf 55531042054213)) (node (lf 106390194929471084095471648) (lf 15839158380) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 5436088333) (lf 3227925) (lf 8191246159524894654478) (lf 5436088333)) (node (lf 59926672416805) (lf 900827139535339566) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448781) (lf 8264979106917989695528) (lf 5436448781) (lf 5436448781)) (node (lf 9076870067985174806694) (lf 78074720927756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 32437673631771) (lf 3162439) (lf 8560081968405024210970) (lf 32437673631771)) (node (lf 3557072917) (lf 1008922877850550356) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 9150422825756193669166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13503584176538181550126) (lf 120957017227296) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 105014166282383) (lf 3482023) (lf 891809487940780080) (lf 105014166282383)) (node (lf 3959857181) (lf 9150539907251877609496) (lf 3959857181) (lf 3959857181)) (node (lf 123709890978005) (lf 9371954905720602493000) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549813) (lf 130856782774366) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483134469) (lf 70927023841377) (lf 1062926485121859596) (lf 2483134469)) (node (lf 11745435815) (lf 1026907585788018718) (lf 1044957166320730200) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 8412724189696705167388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007331) (lf 135799216144398) (lf 15504007331) (lf 15504007331))) (node (node (lf 83417800140907063963435012) (lf 3359007) (lf 9445777878926756741134) (lf 83417800140907063963435012)) (node (lf 129753983254668) (lf 963877534721294388) (lf 129753983254668) (lf 129753983254668)) (node (lf 6375989319) (lf 9150620980841263448104) (lf 6375989319) (lf 6375989319)) (node (lf 15638257865) (lf 81373390077966) (lf 15638257865) (lf 15638257865))) (node (node (lf 18143888236565) (lf 3391829) (lf 8191345245313766752282) (lf 18143888236565)) (node (lf 1515699) (lf 1026943869671735392) (lf 1515699) (lf 1515699)) (node (lf 66526426882121) (lf 9371846808334429126708) (lf 66526426882121) (lf 66526426882121)) (node (lf 16040927409) (lf 140748495257636) (lf 16040927409) (lf 16040927409))) (node (node (lf 53328528793625) (lf 3416479) (lf 990888681219489840) (lf 53328528793625)) (node (lf 11658900736126495326236) (lf 9371657643955939688476) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1826911) (lf 9372081013107238862932) (lf 1826911) (lf 1826911)) (node (lf 113643749955258445950943320) (lf 8559928838321111941132) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13355901063) (lf 141304359002305) (lf 5903651735997144842254) (lf 13355901063)) (node (lf 10920940896786848227364) (lf 1008898684836642856) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15570903238) (lf 7895981169550786134046) (lf 15570903238) (lf 15570903238)) (node (lf 107598678058756990325784612) (lf 891811143516471332) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7822230220957885309060) (lf 3244331) (lf 8560081965106489327636) (lf 7822230220957885309060)) (node (lf 855780697969049742) (lf 1008913531397734458) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510223433) (lf 7379562415175108132908) (lf 6510223433) (lf 6510223433)) (node (lf 16040960235) (lf 87970862596116) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329101) (lf 3162463) (lf 1044923081460056096) (lf 1946329101)) (node (lf 3825639465) (lf 1117019164512288870) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 9371900854828492554298) (lf 6376104027) (lf 6376104027)) (node (lf 679987) (lf 15570108484) (lf 679987) (lf 679987))) (node (node (lf 123708011454623) (lf 900827138058944536) (lf 140746079010884) (lf 123708011454623)) (node (lf 12953575583) (lf 7379472334386467536924) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 12013748250) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114833147) (lf 8559982881516640485388) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 3154370575) (lf 9482770506747171569856) (lf 792711604306575374) (lf 3154370575)) (node (lf 1342104577880981538) (lf 954870334929666092) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925325) (lf 9298167906335885885470) (lf 1925325) (lf 1925325)) (node (lf 61029808365639) (lf 1112510067527876678) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 48930482233365) (lf 3178813) (lf 1071938082557263892) (lf 48930482233365)) (node (lf 11879702701) (lf 1116999922857476160) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 9298113870836938735660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127639725) (lf 10335322138) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 990879889489084556) (lf 3424615) (lf 7305703376888051138596) (lf 990879889489084556)) (node (lf 12416524441) (lf 9150359763266782461976) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 8412616123096857378880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007157) (lf 15838576720) (lf 2007157) (lf 2007157))) (node (node (lf 1017911383462019235) (lf 878297595318222876) (lf 8191345269503022563398) (lf 1017911383462019235)) (node (lf 106115288670369) (lf 7379508363183486566428) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010329689) (lf 13288128563) (lf 70925010329689) (lf 70925010329689)) (node (lf 114852675792889672658419804) (lf 8117306059743079727116) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 155653) (lf 141304224719069) (lf 7305703363693911605260) (lf 155653)) (node (lf 55528894341157) (lf 900805696709787676) (lf 8560289158177139441734) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 7379535384781250838556) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 70925010313305) (lf 974928) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 927828394254614662) (lf 3547567) (lf 8560081961807954444302) (lf 927828394254614662)) (node (lf 3288703013) (lf 1026915282369413164) (lf 3288703013) (lf 3288703013)) (node (lf 1695883) (lf 7379472340983537303592) (lf 1695883) (lf 1695883)) (node (lf 128108608643271) (lf 16576610384) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10330573028833030774806) (lf 3350935) (lf 720660608143589402) (lf 10330573028833030774806)) (node (lf 11879686313) (lf 1008916280780783688) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 9150593961442522431532) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980484269) (lf 122056126218266) (lf 16980484269) (lf 16980484269))) (node (node (lf 52229017165851) (lf 3195245) (lf 90165859614756) (lf 52229017165851)) (node (lf 483355) (lf 7822284261949826400280) (lf 483355) (lf 483355)) (node (lf 51133398294557) (lf 9298167925027583557696) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566565) (lf 15570108504) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335431) (lf 141304358887647) (lf 8781541968785162420236) (lf 1335431)) (node (lf 8412526040113757855906) (lf 878294296917508126) (lf 1153042459476590672) (lf 8412526040113757855906)) (node (lf 1630279) (lf 9150485866255372320796) (lf 1630279) (lf 1630279)) (node (lf 141302345490593) (lf 1112473779751305228) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5570207763) (lf 3408153) (lf 1044913185855504398) (lf 5570207763)) (node (lf 7315234853) (lf 1026916381881040942) (lf 7315234853) (lf 7315234853)) (node (lf 6241755149) (lf 9371783751342576058408) (lf 6241755149) (lf 6241755149)) (node (lf 66527500755017) (lf 96766418878476) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10404369013426501148690) (lf 3195211) (lf 8191246166121964421146) (lf 10404369013426501148690)) (node (lf 1098979476296319140) (lf 1117009268907638868) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553951382) (lf 9150611976940543574062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16040911023) (lf 140748226822176) (lf 16040911023) (lf 16040911023))) (node (node (lf 122606218076303) (lf 3252619) (lf 1071953475719954480) (lf 122606218076303)) (node (lf 4362510381) (lf 6198817663272125448220) (lf 4362510381) (lf 4362510381)) (node (lf 139103322218701) (lf 9150620998433449492552) (lf 139103322218701) (lf 139103322218701)) (node (lf 991351) (lf 130857722298476) (lf 991351) (lf 991351)))) (node (node (node (lf 10000375941) (lf 70926889590881) (lf 9445723834631716569100) (lf 10000375941)) (node (lf 11745419399) (lf 1144001176099864606) (lf 9445795936206219739228) (lf 11745419399)) (node (lf 48933166964805) (lf 9150611967044938924060) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930162520101) (lf 135800021516314) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 99516071190675) (lf 3178789) (lf 8117261028144852451348) (lf 99516071190675)) (node (lf 3288719375) (lf 1116999922052169780) (lf 3288719375) (lf 3288719375)) (node (lf 7449731087) (lf 7084360466799689891884) (lf 7449731087) (lf 7449731087)) (node (lf 15638241449) (lf 9530015758) (lf 15638241449) (lf 15638241449))) (node (node (lf 1946378261) (lf 3473751) (lf 738678305187987488) (lf 1946378261)) (node (lf 1564851) (lf 1135030260728823904) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 7822320309438543102010) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248886961) (lf 120958090969136) (lf 17248886961) (lf 17248886961))) (node (node (lf 6509830173) (lf 3506559) (lf 108857557303364) (lf 6509830173)) (node (lf 4362592303) (lf 7822176177757792567324) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451415) (lf 9298276029010826690656) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284712) (lf 666609715228344332) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1269899) (lf 141304358772929) (lf 9445426598155821203470) (lf 1269899)) (node (lf 128104984289445) (lf 1116985075893731368) (lf 128104984289445) (lf 128104984289445)) (node (lf 876621) (lf 9371720695450234617886) (lf 876621) (lf 876621)) (node (lf 130307766132901) (lf 135801497845808) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5838725143) (lf 3375413) (lf 990873288056537108) (lf 5838725143)) (node (lf 1071961176664227982) (lf 1116999922454822970) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 7822320301741961707564) (lf 14430150867) (lf 14430150867)) (node (lf 1126030764565946594) (lf 9932767252) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 88521223397517) (lf 3440993) (lf 8781541979780278698016) (lf 88521223397517)) (node (lf 8120705081) (lf 1144052856904466556) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 8486511182484352008250) (lf 8255135771) (lf 8255135771)) (node (lf 2007251) (lf 13288276038) (lf 2007251) (lf 2007251))) (node (node (lf 864779649745649816) (lf 1026927927625547800) (lf 108857557385286) (lf 864779649745649816)) (node (lf 12819226783) (lf 9150359765465805717532) (lf 12819226783) (lf 12819226783)) (node (lf 8265145767599913156766) (lf 10738393120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816731) (lf 720652910756888588) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 286727) (lf 1153060609606975724) (lf 891789696731480076) (lf 286727)) (node (lf 95119098552483) (lf 963877533110681628) (lf 9445777909713082318918) (lf 95119098552483)) (node (lf 1153027619828400288) (lf 8486340029205837201436) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 70925010313249) (lf 14765416540) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 2214715405) (lf 3244301) (lf 990869989521653774) (lf 2214715405)) (node (lf 368677) (lf 1116999921515298860) (lf 368677) (lf 368677)) (node (lf 1794187) (lf 6862972514117985091624) (lf 1794187) (lf 1794187)) (node (lf 131407143526599) (lf 135805524607056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 828750302635278484) (lf 3547567) (lf 6493992588950267789338) (lf 828750302635278484)) (node (lf 434227) (lf 1117002668079775816) (lf 434227) (lf 434227)) (node (lf 134154714497172) (lf 9150611975841031946284) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298226494919463764140) (lf 140747824168986) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86441664369572614550765582) (lf 3342701) (lf 990882084149657636) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 8265042148516679974936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057693) (lf 9298113886230101524552) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852433461) (lf 122060555403356) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 9445881521099734106334) (lf 999876089399083020) (lf 1597579)) (node (lf 8412526040113757855876) (lf 837756401438113822) (lf 1153043558988234832) (lf 8412526040113757855876)) (node (lf 98531217821735768226848834) (lf 8412670146501176623132) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564941984) (lf 135799081926668) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161240211) (lf 3522841) (lf 990869989521817614) (lf 14161240211)) (node (lf 130304007577765) (lf 1135014320159031342) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 9298059825442386935848) (lf 15906480269) (lf 15906480269)) (node (lf 66527500738601) (lf 9395961868) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 120409073901723) (lf 3342667) (lf 1044919782925271066) (lf 120409073901723)) (node (lf 466983) (lf 1026938372113596502) (lf 466983) (lf 466983)) (node (lf 53332287348821) (lf 7822257255745224917044) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203773485231) (lf 11006509092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8191210140627843104918) (lf 3449251) (lf 8707755012281399296048) (lf 8191210140627843104918)) (node (lf 8389140525) (lf 7822131141761518780444) (lf 8389140525) (lf 8389140525)) (node (lf 139103053652125) (lf 8265105231896812109908) (lf 139103053652125) (lf 139103053652125)) (node (lf 2040055) (lf 5682236762817187397644) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1543626759) (lf 14167680482238421467232) (lf 5682263785514463297550) (lf 1543626759)) (node (lf 1384489) (lf 878300894658461736) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 9298194926834138529820) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139018789) (lf 98417028759584) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 117110136316053) (lf 3375401) (lf 8707583860102396117012) (lf 117110136316053)) (node (lf 7449468943) (lf 878307492936286266) (lf 7449468943) (lf 7449468943)) (node (lf 16040845519) (lf 7084387488397454164012) (lf 16040845519) (lf 16040845519)) (node (lf 15638012073) (lf 120955809267726) (lf 15638012073) (lf 15638012073))) (node (node (lf 6241361947) (lf 3490139) (lf 792721501253402656) (lf 6241361947)) (node (lf 1564823) (lf 1035953271707844708) (lf 1564823) (lf 1564823)) (node (lf 66526963769417) (lf 9298059835337991585850) (lf 66526963769417) (lf 66526963769417)) (node (lf 140753462198448) (lf 130853695766576) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 6510092321) (lf 878287699444989976) (lf 120952453726276) (lf 6510092321)) (node (lf 4228341791) (lf 9150341751067296202780) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 16577036300) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315186360) (lf 9445399575458545303564) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 95118293049477) (lf 17249050849) (lf 8560009904213916385294) (lf 95118293049477)) (node (lf 8560118009301034123428) (lf 878297596391964716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745539) (lf 9150422816960100646942) (lf 745539) (lf 745539)) (node (lf 9003074085041039229092) (lf 12013142084) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14429659287) (lf 3522869) (lf 891794095449096212) (lf 14429659287)) (node (lf 35737416622121) (lf 900827140743299136) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 8486403088396713525292) (lf 1744981) (lf 1744981)) (node (lf 13429788191944845590604) (lf 127553281785876) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 121506572230797) (lf 3375461) (lf 1062937480238071840) (lf 121506572230797)) (node (lf 12953526453) (lf 7379400274593406222360) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 8486529196882861523002) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 129755660517446) (lf 2056419) (lf 2056419))) (node (node (lf 1008911880453062808) (lf 1144021517937393688) (lf 1062958370958999622) (lf 1008911880453062808)) (node (lf 4362477601) (lf 7822203199355556839452) (lf 4362477601) (lf 4362477601)) (node (lf 9371950412022486253726) (lf 11006828580) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 8191075021639542636556) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 9518817198302440767492) (lf 1153060609204256988) (lf 1044912086343778316) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 1026927927893983260) (lf 122052099637328) (lf 99517413531813)) (node (lf 1630403) (lf 7379562406379015110684) (lf 1630403) (lf 1630403)) (node (lf 70925010214945) (lf 16577708126) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 5436088335) (lf 3162383) (lf 891790796914212878) (lf 5436088335)) (node (lf 892973) (lf 878300895061114926) (lf 892973) (lf 892973)) (node (lf 5436448837) (lf 7379508369780556333096) (lf 5436448837) (lf 5436448837)) (node (lf 9076870068535266394278) (lf 1112511168515915868) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 101165808427158) (lf 3260741) (lf 792718202181648410) (lf 101165808427158)) (node (lf 1466531) (lf 1144024265844047944) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 9372062976718496792620) (lf 52232775721031) (lf 52232775721031)) (node (lf 13503584176538450182222) (lf 108862389141536) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 105014166282395) (lf 3285391) (lf 9445723847825856102436) (lf 105014166282395)) (node (lf 4362559517) (lf 9371846792941266337816) (lf 4362559517) (lf 4362559517)) (node (lf 105181121531399715726917660) (lf 9371909869724328706120) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712114357) (lf 140752253354076) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 1152998479011381260) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 954870333990141982) (lf 999920069864292440) (lf 6912548903)) (node (lf 127008023060679) (lf 8265105201110486532124) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040483) (lf 1112518859728715788) (lf 6913040483) (lf 6913040483))) (node (node (lf 46731190542357) (lf 3277083) (lf 9445723835731228196878) (lf 46731190542357)) (node (lf 129754184655012) (lf 878307492533633076) (lf 129754184655012) (lf 129754184655012)) (node (lf 6376005711) (lf 8486529186987256873000) (lf 6376005711) (lf 6376005711)) (node (lf 13282196222757367775272) (lf 129751768203276) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 8043618171440365453450) (lf 3260753) (lf 990876586591584282) (lf 8043618171440365453450)) (node (lf 516119) (lf 1117010368419266646) (lf 516119) (lf 516119)) (node (lf 53332287348809) (lf 8265006135112823734324) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248936173) (lf 127554355527716) (lf 17248936173) (lf 17248936173))) (node (node (lf 2214846493) (lf 3187075) (lf 1044931877553176624) (lf 2214846493)) (node (lf 8389042205) (lf 8486213928416270598172) (lf 8389042205) (lf 8389042205)) (node (lf 9298167940976811278492) (lf 9298167936022699835476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2039929) (lf 639588118269378572) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134610055) (lf 141304359002361) (lf 666610815545278478) (lf 10134610055)) (node (lf 10920940892388331929636) (lf 954855489308098600) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333810761) (lf 6862945487022662680606) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076773038304280644) (lf 1112511164489383968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7822230220957885309074) (lf 3522857) (lf 792714902841458708) (lf 7822230220957885309074)) (node (lf 131403519221903) (lf 954870335869190202) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 8412553061706957799468) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 2214830093) (lf 3277149) (lf 87966299488288) (lf 2214830093)) (node (lf 9076653869361316282518) (lf 1135032463510175844) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 103972048137830297584173128) (lf 8486457139288823463994) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 958547) (lf 720964) (lf 958547) (lf 958547))) (node (node (lf 123705863954589) (lf 878300893584719896) (lf 130849266335812) (lf 123705863954589)) (node (lf 8523341855) (lf 6641602571436743295004) (lf 8523341855) (lf 8523341855)) (node (lf 123710025162911) (lf 16577052686) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615675) (lf 693631314334793740) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 918828892453707914) (lf 17249018049) (lf 738668409583337486) (lf 918828892453707914)) (node (lf 1044936280432255140) (lf 878307491996762156) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1695949) (lf 9371846796239801221150) (lf 1695949) (lf 1695949)) (node (lf 1099008067021611172) (lf 127555362160708) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 14429708439) (lf 3473719) (lf 999880487445594132) (lf 14429708439)) (node (lf 4362477613) (lf 1026926277485690944) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 7896161321232462676012) (lf 48933972254741) (lf 48933972254741)) (node (lf 110016824868412175078228012) (lf 87971265249306) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 121506572181645) (lf 3539301) (lf 1153009474127724576) (lf 121506572181645)) (node (lf 12953526441) (lf 7822194189957278826520) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 9298194943326812946490) (lf 14967070875) (lf 14967070875)) (node (lf 1859763) (lf 14764703824) (lf 1859763) (lf 1859763))) (node (node (lf 811043) (lf 774704907143184412) (lf 1044943972181147718) (lf 811043)) (node (lf 106115691323553) (lf 9297942725255005323292) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329693) (lf 1466436) (lf 70925010329693) (lf 70925010329693)) (node (lf 8658067549) (lf 6493992581253686394892) (lf 8658067549) (lf 8658067549))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634747966) (lf 8117459182130410602508) (lf 1335429)) (node (lf 99517413499013) (lf 1116999920441557020) (lf 999920069864292432) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 7822320292945868685340) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106390194929471083827036192) (lf 16577822828) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 5436219405) (lf 3277077) (lf 8707754993589701623822) (lf 5436219405)) (node (lf 3288702989) (lf 954870335063883822) (lf 3288702989) (lf 3288702989)) (node (lf 6241755205) (lf 8412553059507934543912) (lf 6241755205) (lf 6241755205)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841))) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 84667764604954) (lf 10404224882845128286226)) (node (lf 93091568007182266614972436) (lf 1026937272601968724) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631495) (lf 8412616113201252728878) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040943847) (lf 122056528871456) (lf 16040943847) (lf 16040943847))) (node (node (lf 122606352326799) (lf 3359091) (lf 96762392510512) (lf 122606352326799)) (node (lf 8389091381) (lf 9298113859841822457880) (lf 8389091381) (lf 8389091381)) (node (lf 139103322218715) (lf 8486529204579442917448) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443547861) (lf 140752387571806) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 70927023841345) (lf 1152998479011446796) (lf 4630618117)) (node (lf 11342766215) (lf 1026927928028200990) (lf 1153043558988234840) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 9150593952646429409308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8634112179769926238370) (lf 806234503185203220) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 83418980732527781374738436) (lf 3440927) (lf 6493947549655459119124) (lf 83418980732527781374738436)) (node (lf 1062946280693858444) (lf 1008913530995081268) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 9298194933431208296488) (lf 7449731143) (lf 7449731143)) (node (lf 15638257833) (lf 84671925010446) (lf 15638257833) (lf 15638257833))) (node (node (lf 18143888236557) (lf 3473749) (lf 8560280126788628873242) (lf 18143888236557)) (node (lf 1564857) (lf 1026943873429831776) (lf 1564857) (lf 1564857)) (node (lf 48934106505241) (lf 9298167918430513791028) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248936113) (lf 11811717168) (lf 17248936113) (lf 17248936113))) (node (node (lf 4362346527) (lf 3359103) (lf 8191345257408394657840) (lf 4362346527)) (node (lf 11658900732827557789724) (lf 6346436651858344083484) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 69825498701915) (lf 9150593984532266614870) (lf 69825498701915) (lf 69825498701915)) (node (lf 113643749955258445950943288) (lf 8707502790911056789516) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13356032135) (lf 17249067257) (lf 6493947546356924235790) (lf 13356032135)) (node (lf 97318121824421) (lf 1008913530189774888) (lf 97318121824421) (lf 97318121824421)) (node (lf 15570903238) (lf 8264916051025648255006) (lf 15570903238) (lf 15570903238)) (node (lf 107598678076773038304034852) (lf 990890335318802468) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1237015) (lf 3260715) (lf 8781442893991406600212) (lf 1237015)) (node (lf 1071961176731410598) (lf 1026922978950807610) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12396644407632502292552) (lf 8265006130714777223212) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906726115) (lf 90169885884436) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129237020685) (lf 3211615) (lf 1062937480237973536) (lf 51129237020685)) (node (lf 3825639449) (lf 1135033563021803622) (lf 3825639449) (lf 3825639449)) (node (lf 6241869907) (lf 8265105217603160948794) (lf 6241869907) (lf 6241869907)) (node (lf 111830139851395718072385586) (lf 15838576708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106113677893785) (lf 954870333587488792) (lf 1044956066809086020) (lf 106113677893785)) (node (lf 17114341567) (lf 7822194192156302082076) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612375) (lf 10335739930) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980599019) (lf 8707556834106585333772) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 5301854223) (lf 3227907) (lf 7305703364793423233038) (lf 5301854223)) (node (lf 1342130966160048162) (lf 963877534184423468) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1679499) (lf 9298185920734395400222) (lf 1679499) (lf 1679499)) (node (lf 108203214782563847118798918) (lf 1112516664597741638) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 48932092911641) (lf 3244349) (lf 1153002877057892372) (lf 48932092911641)) (node (lf 106114751783081) (lf 1135014321366990912) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762089264516544363790356) (lf 8265105209906579554348) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980484325) (lf 108861986488346) (lf 16980484325) (lf 16980484325))) (node (node (lf 990878240020267148) (lf 3457383) (lf 792723699739787300) (lf 990878240020267148)) (node (lf 16711622825) (lf 7379508360984463310872) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 9150485886046581620800) (lf 1810525) (lf 1810525)) (node (lf 8389599349) (lf 15972810832) (lf 8389599349) (lf 8389599349))) (node (node (lf 1351717) (lf 878300893853155356) (lf 8560280150977884684358) (lf 1351717)) (node (lf 141300197695665) (lf 7896017197248293535772) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018337) (lf 13289021510) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304224768237) (lf 8560027917512914272268) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 286725) (lf 141304224653533) (lf 792710505600253964) (lf 286725)) (node (lf 88253503491431971867082756) (lf 900827138327379996) (lf 8707863110767084290118) (lf 88253503491431971867082756)) (node (lf 1153027620231119008) (lf 7822257242551085383708) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332555800609) (lf 2023504) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 927837190347636870) (lf 3383707) (lf 8707655914397899292686) (lf 927837190347636870)) (node (lf 401453) (lf 1026927928967725100) (lf 401453) (lf 401453)) (node (lf 1794243) (lf 8412490009113151242280) (lf 1794243) (lf 1794243)) (node (lf 131407277777095) (lf 127555362160720) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10330573028833030774804) (lf 3375425) (lf 8117288053041151606810) (lf 10330573028833030774804)) (node (lf 12953460909) (lf 1026930675532202056) (lf 12953460909) (lf 12953460909)) (node (lf 134155184283858) (lf 9298167914032467279916) (lf 134155184283858) (lf 134155184283858)) (node (lf 15906480301) (lf 127553684439066) (lf 15906480301) (lf 15906480301))) (node (node (lf 52228882915351) (lf 3244397) (lf 990882084149559332) (lf 52228882915351)) (node (lf 4228341787) (lf 9298023787849274884120) (lf 4228341787) (lf 4228341787)) (node (lf 68725718605853) (lf 9298185939426093072448) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566549) (lf 15838576728) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597575) (lf 141304358756543) (lf 9445624755439914237964) (lf 1597575)) (node (lf 8412490009117514285188) (lf 878296495940796446) (lf 1044957166320730192) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 9298059818845317169180) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345474209) (lf 1112477078286237708) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10134659219) (lf 3424537) (lf 1062927584633421838) (lf 10134659219)) (node (lf 59926403915789) (lf 1026927929101942830) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 8412616109902717845544) (lf 7315496973) (lf 7315496973)) (node (lf 66527500754985) (lf 9395798028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 87421711769747) (lf 3244363) (lf 8560181047596826542106) (lf 87421711769747)) (node (lf 1098979476296319124) (lf 1135023667417153620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108003719927611542) (lf 9371972905825460846638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114718415) (lf 96768029491236) (lf 17114718415) (lf 17114718415))) (node (node (lf 122606218043535) (lf 3375481) (lf 891809488611885104) (lf 122606218043535)) (node (lf 4362510365) (lf 6346391615862070296604) (lf 4362510365) (lf 4362510365)) (node (lf 123709890863261) (lf 9371981927318366765128) (lf 123709890863261) (lf 123709890863261)) (node (lf 1040503) (lf 140753327095916) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074117765) (lf 70926889590849) (lf 8707908114877520871436) (lf 11074117765)) (node (lf 15503581351) (lf 1144021518340046878) (lf 9445795942803289505896) (lf 15503581351)) (node (lf 57729259987013) (lf 9298185919634883772444) (lf 57729259987013) (lf 57729259987013)) (node (lf 55531981545509) (lf 1112510064575086618) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 99516339658901) (lf 3227941) (lf 720657308803399700) (lf 99516339658901)) (node (lf 7449485359) (lf 1135014320561684532) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 7822230229749414133804) (lf 14966972615) (lf 14966972615)) (node (lf 136904835899561) (lf 108861181181966) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 51129237069845) (lf 3490135) (lf 8707601881097975398432) (lf 51129237069845)) (node (lf 1466535) (lf 1135030264486920288) (lf 1466535) (lf 1466535)) (node (lf 66526426865737) (lf 7896107285733515526202) (lf 66526426865737) (lf 66526426865737)) (node (lf 140753462198504) (lf 122057602613296) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 4362346521) (lf 3211649) (lf 1044943972181000260) (lf 4362346521)) (node (lf 4362592287) (lf 8264898035527627112476) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 9150621013826612281444) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812360888) (lf 666609716033650700) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1155085) (lf 17249050873) (lf 6493974567954688507918) (lf 1155085)) (node (lf 128105521160357) (lf 1116999921246863400) (lf 128105521160357) (lf 128105521160357)) (node (lf 647235) (lf 7822257243650597011486) (lf 647235) (lf 647235)) (node (lf 134705812644005) (lf 108863664209988) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10268893331) (lf 3391797) (lf 999880487445495828) (lf 10268893331)) (node (lf 1450033) (lf 1135009370007896122) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 7896107278036934131756) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 9932832788) (lf 1941613) (lf 1941613))) (node (node (lf 121506840682651) (lf 3490145) (lf 990879885126402080) (lf 121506840682651)) (node (lf 3825541145) (lf 6346382606463792283672) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 9150593969139103825978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007219) (lf 120959567364166) (lf 2007219) (lf 2007219))) (node (node (lf 1008894837821505688) (lf 1035935126880305176) (lf 990900775847329862) (lf 1008894837821505688)) (node (lf 17114325167) (lf 9297933718055750565916) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194654) (lf 16577200160) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816699) (lf 7305631306099873546252) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 286739) (lf 1153060609606975708) (lf 76971183210508) (lf 286739)) (node (lf 99517145063587) (lf 1008892087766876188) (lf 8781713137456840015942) (lf 99517145063587)) (node (lf 1597507) (lf 9150422815860589019164) (lf 1597507) (lf 1597507)) (node (lf 70925010280529) (lf 14764925020) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 3288457229) (lf 3260685) (lf 1044913185855406094) (lf 3288457229)) (node (lf 3020201997) (lf 1135001673426501676) (lf 3020201997) (lf 3020201997)) (node (lf 1925259) (lf 7379481348182792060968) (lf 1925259) (lf 1925259)) (node (lf 131407143526567) (lf 135804584968280) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 87971199107220) (lf 3178821) (lf 738675005847797786) (lf 87971199107220)) (node (lf 483379) (lf 1117002671837872200) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 9298185928430976794668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1957999) (lf 90170691190816) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572064459407374) (lf 3162479) (lf 999889283538616356) (lf 86441664369572064459407374)) (node (lf 137451504287898) (lf 8412616101106624823320) (lf 137451504287898) (lf 137451504287898)) (node (lf 68725718556701) (lf 9371900862525073948744) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980582645) (lf 127558113624156) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1335443) (lf 9445881521099734106302) (lf 1044912086343876620) (lf 1335443)) (node (lf 1368103) (lf 878304192522305566) (lf 1062977062656868432) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9150539909450900865052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564941984) (lf 135799081992204) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7748434236364146507923) (lf 3162395) (lf 1152999578523074574) (lf 7748434236364146507923)) (node (lf 130304007577741) (lf 1144021519413788718) (lf 130304007577741) (lf 130304007577741)) (node (lf 129757137707148) (lf 9371846801737359360040) (lf 129757137707148) (lf 129757137707148)) (node (lf 57731139051561) (lf 120955675049996) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6862900449933387776138) (lf 3178833) (lf 1062934181703188506) (lf 6862900449933387776138)) (node (lf 466967) (lf 1026938375871692886) (lf 466967) (lf 466967)) (node (lf 48934106603593) (lf 8264979113515059462196) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773452463) (lf 11006574628) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140627843072142) (lf 3473785) (lf 96762929479728) (lf 8191210140627843072142)) (node (lf 8389140509) (lf 7895918118056491204636) (lf 8389140509) (lf 8389140509)) (node (lf 9298167940976811344076) (lf 9150548947436481200212) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089207) (lf 6493893502061884063756) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2617368583) (lf 14167680482238421467200) (lf 5903624714399380570126) (lf 2617368583)) (node (lf 57727649128485) (lf 878304193193394216) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933703852101) (lf 9298275991627431346204) (lf 48933703852101) (lf 48933703852101)) (node (lf 64328745918533) (lf 135800424103968) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 117110136348821) (lf 3408169) (lf 6493992585651732906004) (lf 117110136348821)) (node (lf 91277957943850287122137102) (lf 900822189384204346) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972559) (lf 7379535393577343860780) (lf 14966972559) (lf 14966972559)) (node (lf 136904835670185) (lf 122055320911886) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 18143888187405) (lf 3178845) (lf 8117360113933724549152) (lf 18143888187405)) (node (lf 2023615) (lf 1117018061242564708) (lf 2023615) (lf 2023615)) (node (lf 53332287234073) (lf 9371846811632964010042) (lf 53332287234073) (lf 53332287234073)) (node (lf 140753462165680) (lf 140749300564016) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 87046201075363972919820312) (lf 878288798956634136) (lf 122052099571780) (lf 87046201075363972919820312)) (node (lf 8523341883) (lf 9297915703657241051164) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424395685918) (lf 9529876494) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056315) (lf 5903651734897633214476) (lf 2056315) (lf 2056315)))) (node (node (node (lf 774704907278172292) (lf 17249050817) (lf 8707583856803861233678) (lf 774704907278172292)) (node (lf 1044931881915957412) (lf 878300894926897196) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 876611) (lf 9297996769550045495326) (lf 876611) (lf 876611)) (node (lf 1062977070778040484) (lf 12013207620) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10671546515) (lf 3359031) (lf 8191246162823429537812) (lf 10671546515)) (node (lf 3288719401) (lf 954870336271843392) (lf 3288719401) (lf 3288719401)) (node (lf 46734814781461) (lf 9150485875051465343020) (lf 46734814781461) (lf 46734814781461)) (node (lf 13429788191944845590572) (lf 129752305074196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88521223348365) (lf 3391845) (lf 1071944679627030560) (lf 88521223348365)) (node (lf 12416622761) (lf 7822122132363240767512) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 9150611983537613340730) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 130855172161606) (lf 2056403) (lf 2056403))) (node (node (lf 1335331) (lf 878288799225069596) (lf 1071965570347958342) (lf 1335331)) (node (lf 8657575985) (lf 8264925057125391384604) (lf 8657575985) (lf 8657575985)) (node (lf 1843297) (lf 12013928496) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 8560009903114404757516) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 1062926485121695756) (lf 1106053)) (node (lf 95119098552453) (lf 1035913685531148316) (lf 127550328864848) (lf 95119098552453)) (node (lf 1728707) (lf 7896071240443822080028) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537232) (lf 15570722920) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5436219407) (lf 3326223) (lf 891790797451083790) (lf 5436219407)) (node (lf 7315234829) (lf 878304193596047406) (lf 7315234829) (lf 7315234829)) (node (lf 6241787981) (lf 7379535391378320605224) (lf 6241787981) (lf 6241787981)) (node (lf 9076843046387410583718) (lf 1071986465699643500) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 101165808427156) (lf 3293509) (lf 8117360110635189665818) (lf 101165808427156)) (node (lf 1466515) (lf 1144024269602144328) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 9372080991117006307372) (lf 52232641470535) (lf 52232641470535)) (node (lf 13503516619794991923246) (lf 10738073632) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 122606352326811) (lf 3309935) (lf 9445777891021384646692) (lf 122606352326811)) (node (lf 8389140539) (lf 7896161310237346398232) (lf 8389140539) (lf 8389140539)) (node (lf 105181121517887267174711324) (lf 9150593976835685220424) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980549861) (lf 127558247841886) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1089541) (lf 2105473) (lf 990868890010189836) (lf 1089541)) (node (lf 6912598055) (lf 963877533244899358) (lf 1062970465587003480) (lf 6912598055)) (node (lf 118210990497927) (lf 9150548916650155622428) (lf 118210990497927) (lf 118210990497927)) (node (lf 15504023779) (lf 792711603165724686) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801155093) (lf 3293467) (lf 8781650056275731136526) (lf 46732801155093)) (node (lf 1062946280693858444) (lf 900827139937992756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 9150611973642008690728) (lf 7449747535) (lf 7449747535)) (node (lf 15638257893) (lf 130851279847436) (lf 15638257893) (lf 15638257893))) (node (node (lf 8043618172539877081226) (lf 3293521) (lf 999883785980543002) (lf 8043618172539877081226)) (node (lf 319511) (lf 1135024766928781398) (lf 319511) (lf 319511)) (node (lf 66526963769431) (lf 9298023803242437673012) (lf 66526963769431) (lf 66526963769431)) (node (lf 16040960177) (lf 129753378816036) (lf 16040960177) (lf 16040960177))) (node (node (lf 2214846489) (lf 3219847) (lf 1062946276331094064) (lf 2214846489)) (node (lf 8388976669) (lf 9150296715071022415900) (lf 8388976669) (lf 8388976669)) (node (lf 9298154428528259072156) (lf 9298185950421209350228) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926621122665) (lf 8117206980551277395980) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11208351879) (lf 17249067261) (lf 8117234003248553295886) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 954870334661230632) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15570903238) (lf 9297915704756752678942) (lf 15570903238) (lf 15570903238)) (node (lf 107598678076773038304280612) (lf 98417297096740) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7822230218758660702340) (lf 3162411) (lf 792714903646765076) (lf 7822230218758660702340)) (node (lf 131403384938639) (lf 963877535123947578) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 9150422824656682041388) (lf 5436465225) (lf 5436465225)) (node (lf 893035) (lf 140747018862606) (lf 893035) (lf 893035))) (node (node (lf 51129505521677) (lf 3293533) (lf 87966836359200) (lf 51129505521677)) (node (lf 1515577) (lf 1144039659006836836) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 9150539925943575281722) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 958515) (lf 14764703812) (lf 958515) (lf 958515))) (node (node (lf 106113677910169) (lf 878304192119652376) (lf 140746078945348) (lf 106113677910169)) (node (lf 12953575611) (lf 6862963500321660567580) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862863) (lf 12013699092) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523833435) (lf 8117261023746805940236) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 7527046286980775231620) (lf 141303956119745) (lf 8560027918612425900046) (lf 7527046286980775231620)) (node (lf 3959808045) (lf 900814492802809900) (lf 3959808045) (lf 3959808045)) (node (lf 1679555) (lf 9298113863140357341214) (lf 1679555) (lf 1679555)) (node (lf 1892455) (lf 108863664291910) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3506487) (lf 1044916484390387732) (lf 1253401)) (node (lf 4362477609) (lf 1026927930309902400) (lf 4362477609) (lf 4362477609)) (node (lf 51132995510293) (lf 8265096202707324796972) (lf 51132995510293) (lf 51132995510293)) (node (lf 13429788191944442740780) (lf 90170288537626) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 720662262378037388) (lf 3359079) (lf 8191345248612301635616) (lf 720662262378037388)) (node (lf 12953526425) (lf 7895981166252251250712) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 9298276008120105762874) (lf 14698569883) (lf 14698569883)) (node (lf 1728691) (lf 14898937936) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 878296495806578716) (lf 1071965570348023878) (lf 11208532131)) (node (lf 141300197744817) (lf 6862999529118679597084) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051105) (lf 974916) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389566573) (lf 738667309266403340) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634616894) (lf 8191246158425383026700) (lf 1597573)) (node (lf 125906229502117) (lf 1134992877333479452) (lf 1044956066809086032) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 8265042150715703230492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106390194929469984315408416) (lf 15973376110) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 5436219425) (lf 3293461) (lf 78071231807502) (lf 5436219425)) (node (lf 7315267629) (lf 963877534318641198) (lf 7315267629) (lf 7315267629)) (node (lf 7315497029) (lf 8486340035802906968104) (lf 7315497029) (lf 7315497029)) (node (lf 66527500755045) (lf 84671790792716) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10404368998033204142098) (lf 3227975) (lf 990876586591420442) (lf 10404368998033204142098)) (node (lf 101716973625493) (lf 1026937276360065108) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9371846805035894243374) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114718443) (lf 127554087092256) (lf 17114718443) (lf 17114718443))) (node (node (lf 122608365609119) (lf 3391859) (lf 96762929381424) (lf 122608365609119)) (node (lf 3959791645) (lf 8265105198911463276568) (lf 3959791645) (lf 3959791645)) (node (lf 123709890977949) (lf 9150611991234194735176) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443547829) (lf 129757942218856) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 70927023808609) (lf 8191345237617185357836) (lf 2483200005)) (node (lf 15503532199) (lf 1035935127282958366) (lf 1153051255569743960) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 9298167905236374257692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 135799618863124) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237074) (lf 3490079) (lf 693635711039127572) (lf 83418980840616371656237074)) (node (lf 1433647) (lf 1026919680415924276) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 8412499018511429255212) (lf 5302181903) (lf 5302181903)) (node (lf 136904835915945) (lf 87970459942926) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214830107) (lf 3359063) (lf 9445723842328297963546) (lf 2214830107)) (node (lf 1515687) (lf 1035951072684589152) (lf 1515687) (lf 1515687)) (node (lf 66526426882073) (lf 9298185932829023305780) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248919785) (lf 108863462883376) (lf 17248919785) (lf 17248919785))) (node (node (lf 6509830175) (lf 3383707) (lf 8707854091473201627184) (lf 6509830175)) (node (lf 11658900736126092673052) (lf 6420223628153316507676) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 69825498701911) (lf 9298167937122211463254) (lf 69825498701911) (lf 69825498701911)) (node (lf 113643749955258445950812216) (lf 5682263784414951669772) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 891803995751956615) (lf 141304358969537) (lf 693632413309550606) (lf 891803995751956615)) (node (lf 128104447402149) (lf 1026913083346157608) (lf 128104447402149) (lf 128104447402149)) (node (lf 1900745) (lf 8412490003615593103390) (lf 1900745) (lf 1900745)) (node (lf 130307766132963) (lf 1153019921904435236) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 2080579607) (lf 3309867) (lf 891794094777991188) (lf 2080579607)) (node (lf 1071953480082833550) (lf 1026927929907249210) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728595) (lf 9150449846254446313516) (lf 1728595) (lf 1728595)) (node (lf 16846266603) (lf 96766955749396) (lf 16846266603) (lf 16846266603))) (node (node (lf 6241361941) (lf 3277151) (lf 891800693055733792) (lf 6241361941)) (node (lf 8120639541) (lf 1144040762276560998) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 9150548933142830039098) (lf 6241869851) (lf 6241869851)) (node (lf 2023669) (lf 15972810820) (lf 2023669) (lf 2023669))) (node (node (lf 123705863938201) (lf 963877532842246168) (lf 1062970465587003460) (lf 123705863938201)) (node (lf 12819325103) (lf 8264916049926136627228) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099679) (lf 16577151002) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599003) (lf 9445426597056309575692) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 5301985295) (lf 3293443) (lf 792711605111881742) (lf 5301985295)) (node (lf 1342130966965370924) (lf 1008900883859898412) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695939) (lf 9298275992726942973982) (lf 1695939) (lf 1695939)) (node (lf 108203214782563847118798886) (lf 1062958375723958342) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10330428900450345598996) (lf 3277117) (lf 990873288056700948) (lf 10330428900450345598996)) (node (lf 11879702697) (lf 1144021520621748288) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 9150548925446248644652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906676941) (lf 10335420442) (lf 15906676941) (lf 15906676941))) (node (node (lf 990879889489035404) (lf 3539303) (lf 8117360116132747804708) (lf 990879889489035404)) (node (lf 16711622809) (lf 9150395792063801491480) (lf 16711622809) (lf 16711622809)) (node (lf 53332555817045) (lf 9298059838636526469184) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121131109) (lf 17180917840) (lf 8121131109) (lf 8121131109))) (node (node (lf 29140078370853) (lf 837755301926486044) (lf 8707854103567829532742) (lf 29140078370853)) (node (lf 141300197695649) (lf 8412526031313100505116) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010329681) (lf 16577511494) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768221) (lf 8707601870102859120652) (lf 141304224768221) (lf 141304224768221)))))) (node (node (node (node (node (lf 548869) (lf 139104664527069) (lf 8117360102938608271372) (lf 548869)) (node (lf 88255274378863047984037892) (lf 954848892238331932) (lf 8781650087062056714310) (lf 88255274378863047984037892)) (node (lf 1153027620231053472) (lf 8264979100320919928860) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 70925010313297) (lf 1466456) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 927837191354310794) (lf 3178765) (lf 891790796243107854) (lf 927837191354310794)) (node (lf 3288702989) (lf 1035935128222482476) (lf 3288702989) (lf 3288702989)) (node (lf 1925315) (lf 8486276985408123666472) (lf 1925315) (lf 1925315)) (node (lf 131407277777063) (lf 135805256138832) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 88520954929301) (lf 3440961) (lf 8560009910810986151962) (lf 88520954929301)) (node (lf 12953460905) (lf 1026930679290298440) (lf 12953460905) (lf 12953460905)) (node (lf 120960574963860) (lf 9371954890327439704108) (lf 120960574963860) (lf 120960574963860)) (node (lf 139104127590573) (lf 129752707727386) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52228882915343) (lf 3260781) (lf 1071946878650187812) (lf 52228882915343)) (node (lf 104466155454618) (lf 7822320290746845429784) (lf 104466155454618) (lf 104466155454618)) (node (lf 68725987057749) (lf 9298194946625347829824) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564565) (lf 15972810840) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1204363) (lf 140204578824415) (lf 76971720179724) (lf 1204363)) (node (lf 8412526037914533249156) (lf 878297595452440606) (lf 1062971565098647632) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 9371846795140289593372) (lf 56630687899719) (lf 56630687899719)) (node (lf 140752589668572) (lf 806234502648332300) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10403094675) (lf 3473689) (lf 1071934784022380558) (lf 10403094675)) (node (lf 7315234829) (lf 1035935128356700206) (lf 7315234829) (lf 7315234829)) (node (lf 15906611405) (lf 8486403086197690269736) (lf 15906611405) (lf 15906611405)) (node (lf 57731273269289) (lf 108861046964236) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 102815008792731) (lf 3260747) (lf 990876586591518746) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 1144030866671910996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 7084387492795500675124) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114718383) (lf 11006410788) (lf 17114718383) (lf 17114718383))) (node (node (lf 122608365592719) (lf 3408249) (lf 891809489148756016) (lf 122608365592719)) (node (lf 8389140533) (lf 6862900449926877265948) (lf 8389140533) (lf 8389140533)) (node (lf 139103322218653) (lf 9372062992111659581512) (lf 139103322218653) (lf 139103322218653)) (node (lf 974951) (lf 140753461313646) (lf 974951) (lf 974951)))) (node (node (node (lf 11074183301) (lf 70926889394241) (lf 8781695091172493295628) (lf 11074183301)) (node (lf 15503515783) (lf 878296496611885096) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852103) (lf 9371972895929856196636) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930430971973) (lf 1112511164086730778) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 117108525703317) (lf 3309861) (lf 720657309608706068) (lf 117108525703317)) (node (lf 61026184060967) (lf 1144021519816441908) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040714439) (lf 8264952087519248678956) (lf 16040714439) (lf 16040714439)) (node (lf 16712016073) (lf 9530114062) (lf 16712016073) (lf 16712016073))) (node (node (lf 1946378253) (lf 3211609) (lf 792721499911225376) (lf 1946378253)) (node (lf 1466519) (lf 1144037463741677664) (lf 1466519) (lf 1466519)) (node (lf 48933972287513) (lf 8265042167208377647162) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153052362330144944) (lf 127555160834096) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 6509830169) (lf 3277185) (lf 1153030364848504900) (lf 6509830169)) (node (lf 8523358271) (lf 8412471988117571960860) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 9298276031209849946212) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284664) (lf 666609716570521612) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 3020136461) (lf 141304224751841) (lf 720654011073822734) (lf 3020136461)) (node (lf 128105521225897) (lf 1135014319756378152) (lf 128105521225897) (lf 128105521225897)) (node (lf 745551) (lf 7896044219945569435678) (lf 745551) (lf 745551)) (node (lf 134706081079461) (lf 135802974158916) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10671562903) (lf 3473717) (lf 1044916484390289428) (lf 10671562903)) (node (lf 26941189365801) (lf 1135014320964337722) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 8265042159511796252716) (lf 14430134419) (lf 14430134419)) (node (lf 68726792478821) (lf 120956211920916) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 86322065875085) (lf 3514795) (lf 999887084515360800) (lf 86322065875085)) (node (lf 8120639529) (lf 6641530511643681980440) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 9298167921729048674362) (lf 14967087323) (lf 14967087323)) (node (lf 2056439) (lf 122059079008326) (lf 2056439) (lf 2056439))) (node (node (lf 1008911880453079196) (lf 1116999920173121560) (lf 999907975236288582) (lf 1008911880453079196)) (node (lf 17114325151) (lf 9371720694350722990108) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 11006271524) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846250171) (lf 720652911562194956) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 548883) (lf 1153060609606910172) (lf 76971720081420) (lf 548883)) (node (lf 99517413499043) (lf 1008913529384468508) (lf 9445795924111591833670) (lf 99517413499043)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 53332287299617) (lf 16577691740) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5435940877) (lf 3293453) (lf 1062927584633323534) (lf 5435940877)) (node (lf 7315234853) (lf 1135014320024813612) (lf 7315234853) (lf 7315234853)) (node (lf 8634058124478226382986) (lf 8412499016312405999656) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 131407143297191) (lf 135805256138840) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 828750302635278484) (lf 3195205) (lf 738675006653104154) (lf 828750302635278484)) (node (lf 1482931) (lf 1135017066589290568) (lf 1482931) (lf 1482931)) (node (lf 134155184283796) (lf 9371972904725949218860) (lf 134155184283796) (lf 134155184283796)) (node (lf 69826438324327) (lf 96767761055776) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 88521357615255) (lf 3211631) (lf 1044925280483409956) (lf 88521357615255)) (node (lf 4362559541) (lf 9150485864056349065240) (lf 4362559541) (lf 4362559541)) (node (lf 105181121531399715726983244) (lf 8265105225299742343240) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16712114405) (lf 129757136912476) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 1062926485121794060) (lf 1597587)) (node (lf 3154452519) (lf 878307491057238046) (lf 1071986461069115472) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 9298113862040845713436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140752589668512) (lf 1112510063635562508) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1220629) (lf 3195163) (lf 8191345238716696985614) (lf 1220629)) (node (lf 130303739076749) (lf 837768496066019380) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9298113868637915480104) (lf 1695823) (lf 1695823)) (node (lf 66527500509225) (lf 122055186694156) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 8043492070650799079562) (lf 3211601) (lf 1071941381092147226) (lf 8043492070650799079562)) (node (lf 516147) (lf 1035945575126450262) (lf 516147) (lf 516147)) (node (lf 66526426882133) (lf 8412553066105004310580) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372022478413690945710) (lf 120957285662756) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8191210140077751713934) (lf 3506553) (lf 990888681219424304) (lf 8191210140077751713934)) (node (lf 3557138461) (lf 8264852999531353325596) (lf 3557138461) (lf 3557138461)) (node (lf 8265136760400524181660) (lf 8486511196778003169364) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023655) (lf 639588117464072204) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4764852231) (lf 14167680482238421270592) (lf 6493920524759159963662) (lf 4764852231)) (node (lf 10920724719606218145828) (lf 878307491728326696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 57729796874309) (lf 9372062967922403770396) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930162274341) (lf 135800424169504) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6641530511650192507012) (lf 3424553) (lf 738671707312914452) (lf 6641530511650192507012)) (node (lf 97318524477583) (lf 900827140340645946) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 7822257251347178405932) (lf 16040714383) (lf 16040714383)) (node (lf 9150634525732254580904) (lf 127552879132686) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214830101) (lf 3195229) (lf 8560081971703559094304) (lf 2214830101)) (node (lf 1368215) (lf 1117018065000661092) (lf 1368215) (lf 1368215)) (node (lf 66526963769369) (lf 8265096210403906191418) (lf 66526963769369) (lf 66526963769369)) (node (lf 140753327947952) (lf 13288128580) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 88521357631641) (lf 878294296514854936) (lf 127550328799300) (lf 88521357631641)) (node (lf 4228243487) (lf 9371702679952213475356) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862875) (lf 12013649934) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849851) (lf 693631312992616460) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 918820095354028164) (lf 141304224555201) (lf 6493992582353198022670) (lf 918820095354028164)) (node (lf 1044936279962468516) (lf 837764098019508268) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 9371783745845017919518) (lf 876635) (lf 876635)) (node (lf 1099005867797004452) (lf 16576610372) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14429642899) (lf 3408183) (lf 81369766690836) (lf 14429642899)) (node (lf 4362477615) (lf 963877535526600768) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076869) (lf 9298059827641410191404) (lf 51133264076869) (lf 51133264076869)) (node (lf 13429720636300764741676) (lf 130851816718356) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 121506840682645) (lf 3424613) (lf 1153009474127659040) (lf 121506840682645)) (node (lf 12416622745) (lf 8264843990133075312664) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 9298185936127558189114) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 140750776959046) (lf 2056371) (lf 2056371))) (node (node (lf 303139) (lf 756690508633669660) (lf 1153030364848586822) (lf 303139)) (node (lf 8657575969) (lf 8412499009715336232988) (lf 8657575969) (lf 8657575969)) (node (lf 53332690051161) (lf 16577331248) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926889492573) (lf 8707583855704349605900) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1138821) (lf 70927023726687) (lf 1071933684510654476) (lf 1138821)) (node (lf 125905692598437) (lf 1035935127148740636) (lf 129749620555856) (lf 125905692598437)) (node (lf 1859779) (lf 8486367050803601473564) (lf 1859779) (lf 1859779)) (node (lf 106390194929471084095537184) (lf 16577790056) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 3288604685) (lf 3178773) (lf 8117459183229922230286) (lf 3288604685)) (node (lf 3288703013) (lf 878307492130979886) (lf 3288703013) (lf 3288703013)) (node (lf 7315529805) (lf 7822257249148155150376) (lf 7315529805) (lf 7315529805)) (node (lf 9076870068535266164902) (lf 1112519965682810988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269787) (lf 3342661) (lf 8191147086930162090010) (lf 1269787)) (node (lf 1482805) (lf 963886881576763476) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 8264979110216524578862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13503584176538449985582) (lf 10738139168) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88521357582479) (lf 3342703) (lf 9445795905419894161444) (lf 88521357582479)) (node (lf 3959857197) (lf 8265096191712208519192) (lf 3959857197) (lf 3959857197)) (node (lf 105181121531399715324264476) (lf 9298167929425630068808) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980549845) (lf 129757271130206) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409392645) (lf 70927023841401) (lf 1044912086343942156) (lf 1409392645)) (node (lf 11342766243) (lf 1008913529518686238) (lf 1153042459476590680) (lf 11342766243)) (node (lf 127007083520135) (lf 9371909845535072895004) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772475619) (lf 98415820800014) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801187861) (lf 3326235) (lf 8707908115977032499214) (lf 46732801187861)) (node (lf 129754184654988) (lf 954870335466537012) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465167) (lf 9298185926231953539112) (lf 5436465167) (lf 5436465167)) (node (lf 16712016103) (lf 140746884644876) (lf 16712016103) (lf 16712016103))) (node (node (lf 1286173) (lf 3342673) (lf 1153006175592841242) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 1144031966183538774) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287348761) (lf 9298059832039456702516) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248936169) (lf 130852890460196) (lf 17248936169) (lf 17248936169))) (node (node (lf 35736342749209) (lf 3391869) (lf 1071953475720052784) (lf 35736342749209)) (node (lf 11658630516849915559964) (lf 9297870667660967264284) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 9298167940976408625308) (lf 9298276022413756923988) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926621024345) (lf 8190993956846249820172) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 13355835527) (lf 141304359002337) (lf 8559955861018387841038) (lf 13355835527)) (node (lf 10920940896786848227366) (lf 963877533915988008) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1646790) (lf 7084324430306089467934) (lf 1646790) (lf 1646790)) (node (lf 107598382910851810972958756) (lf 135800692441124) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7822230220957683957892) (lf 3195179) (lf 8117360107336654782484) (lf 7822230220957683957892)) (node (lf 131404458745999) (lf 1008908580441292858) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223439) (lf 9297996777246626889772) (lf 6510223439) (lf 6510223439)) (node (lf 909419) (lf 84672327663636) (lf 909419) (lf 909419))) (node (node (lf 6241394717) (lf 3342685) (lf 999887084515262496) (lf 6241394717)) (node (lf 4362543157) (lf 1144039662764933220) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 9298113878533520130106) (lf 1794139) (lf 1794139)) (node (lf 811091) (lf 14898937924) (lf 811091) (lf 811091))) (node (node (lf 123705863954585) (lf 878307490654584856) (lf 129749620555844) (lf 123705863954585)) (node (lf 12953575599) (lf 7084324429206577840156) (lf 12953575599) (lf 12953575599)) (node (lf 123710025097375) (lf 10335182874) (lf 123710025097375) (lf 123710025097375)) (node (lf 8523833403) (lf 8191048000041778364428) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1171471) (lf 17248821441) (lf 8707601871202370748430) (lf 1171471)) (node (lf 7181033507) (lf 900827139401121836) (lf 7181033507) (lf 7181033507)) (node (lf 1794253) (lf 9298122870339612098590) (lf 1794253) (lf 1794253)) (node (lf 61029942616135) (lf 990900781685899334) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 48930482233367) (lf 3522871) (lf 1062930883168305172) (lf 48930482233367)) (node (lf 106114751783085) (lf 1035935129564659776) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 9150539918246993887276) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980484331) (lf 96767358402586) (lf 16980484331) (lf 16980484331))) (node (node (lf 990879889489084564) (lf 3408231) (lf 792723698934480932) (lf 990879889489084564)) (node (lf 16711688377) (lf 8264916047727113371672) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 9372062984415078187066) (lf 16846119067) (lf 16846119067)) (node (lf 9224480056518695862450) (lf 15570108496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15235063971) (lf 783712106397941788) (lf 1153030364848652358) (lf 15235063971)) (node (lf 141300197744801) (lf 7084360458003596869660) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018385) (lf 2023492) (lf 53332690018385) (lf 53332690018385)) (node (lf 8389501021) (lf 738667310071709708) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 1138823) (lf 115457138711701987074490430) (lf 8560181039900245147660) (lf 1138823)) (node (lf 125906229436549) (lf 1135014318951071772) (lf 1062970465587003472) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 8412616103305648078876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490653) (lf 17181335680) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1204243) (lf 3326229) (lf 990869989521752078) (lf 1204243)) (node (lf 59926672416781) (lf 1008901983371526190) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167947789) (lf 9150422822457658785832) (lf 5167947789) (lf 5167947789)) (node (lf 57731273498697) (lf 87970325725196) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10404369013426501156891) (lf 3293511) (lf 1044919782925172762) (lf 10404369013426501156891)) (node (lf 134702322458773) (lf 1035944475614822484) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 8265096203806836424750) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040943791) (lf 129753110380576) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421577519247) (lf 3424627) (lf 990888681219326000) (lf 87421577519247)) (node (lf 8389091373) (lf 9150548914451132366872) (lf 8389091373) (lf 8389091373)) (node (lf 139103322218709) (lf 9298185943824139583560) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 130857453863016) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630683653) (lf 70927023808577) (lf 8560280119092047478796) (lf 4630683653)) (node (lf 11745419427) (lf 1116999920575774750) (lf 8781650099156684619868) (lf 11745419427)) (node (lf 1646665) (lf 9371954881531346681884) (lf 1646665) (lf 1646665)) (node (lf 57731139264581) (lf 806234503587856410) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 83418980840616371454885892) (lf 3178785) (lf 693635711844433940) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 1026927929504596020) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 9150368781461153497132) (lf 7449862223) (lf 7449862223)) (node (lf 16712016101) (lf 90169483231246) (lf 16712016101) (lf 16712016101))) (node (node (lf 51129505521691) (lf 3408215) (lf 6493992592248802672672) (lf 51129505521691)) (node (lf 1515671) (lf 1117015862219309152) (lf 1515671) (lf 1515671)) (node (lf 53332287332425) (lf 8265006138411358617658) (lf 53332287332425) (lf 53332287332425)) (node (lf 15906709681) (lf 11811815472) (lf 15906709681) (lf 15906709681))) (node (node (lf 53330676293663) (lf 3408255) (lf 8781650074967428808752) (lf 53330676293663)) (node (lf 1564735) (lf 6862945485923151052828) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 9298185957018279116896) (lf 53332690001951) (lf 53332690001951)) (node (lf 113643491687329514818043960) (lf 5903624713299868942348) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1155211) (lf 17249067233) (lf 8117261024846317568014) (lf 1155211)) (node (lf 128104984289447) (lf 1026927928699289640) (lf 128104984289447) (lf 128104984289447)) (node (lf 647245) (lf 9150359766565317345310) (lf 647245) (lf 647245)) (node (lf 130307497681061) (lf 98418102403120) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1677910023) (lf 3326251) (lf 81369229721620) (lf 1677910023)) (node (lf 1071961176731410574) (lf 1035935129162006586) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167571) (lf 9298023798844391161900) (lf 5839167571) (lf 5839167571)) (node (lf 16040943843) (lf 9932668948) (lf 16040943843) (lf 16040943843))) (node (node (lf 6241361933) (lf 3318163) (lf 8117459193125526880288) (lf 6241361933)) (node (lf 4362543145) (lf 1135043458626453624) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 9371909862027747311674) (lf 6376087579) (lf 6376087579)) (node (lf 2056437) (lf 17180917828) (lf 2056437) (lf 2056437))) (node (node (lf 123708011454621) (lf 1008913529116033048) (lf 1044957166320730180) (lf 123708011454621)) (node (lf 12819325087) (lf 8412490002516081475612) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 10737836064) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980598971) (lf 6051252709085342334988) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9961593105864873598982) (lf 3318163) (lf 8117360104038119899150) (lf 9961593105864873598982)) (node (lf 1342130966965354530) (lf 1008900880973979692) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794255) (lf 9372080983420424912926) (lf 1794255) (lf 1794255)) (node (lf 108203214755541699262988326) (lf 1112518863621029958) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10330573015638421454868) (lf 3309885) (lf 1153002877057957908) (lf 10330573015638421454868)) (node (lf 12953460911) (lf 954873085252239432) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400518164) (lf 9371909854331165917228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15906676909) (lf 10335485978) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302559) (lf 3309929) (lf 8707655926492527198244) (lf 1302559)) (node (lf 9150449853405299277976) (lf 7379535382582227583000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057755) (lf 9371846814931498893376) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121131093) (lf 14764703832) (lf 8121131093) (lf 8121131093))) (node (node (lf 55528357437477) (lf 878304192388087836) (lf 8781641079862801956934) (lf 55528357437477)) (node (lf 141300197630113) (lf 9371756723147742019612) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 655411) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105067180253) (lf 9445471633052583362572) (lf 139105067180253) (lf 139105067180253)))))))
set_option maxRecDepth 524288 in
private def p41109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc3009240a4574e2c91185ef24554e2e2fc860d0c06486a013c027003212ac03a5389832e06641a953878466491a9c2c95f131117a61bc81128bcb17a423f85e4a707120424485e28e3b1c9438e848ea70303bc29152f38f5a0f84979482f8f5a20ba1c3c7df10150c8e188832506460e1c023820f014e00ca9bfc37b04e14df618780c506de0c929bdc06326e70c449b953799fc205248a653778c4216ca495c92b08e14dd6487892ea6e70f7c1c353718706445a3e3c7ab0f8d4dbe03093368a1f1eac287536d87b6100a98ec7ab0d8e23c23e5c7ab0f9529be53789fd073e27ca537c3a1076a29ba832c4eb0b593eb67d6806120ca017c7f0808f229126ee98e89baa6d726d44c1526f8f5649ba9b4c37d24dd4d9e031806107b203cc0d453618d924d82521c06300c20cfc19d81a894570f041e38a2b11d6290a9b2c90526c726f44dd4fad80be01849b18fad013241f29b1c08b012640129b0c7ab06f61f1254fc55f030e047253eca9f04ea29f29afc1df080d4d76050811c921f26d4487535b823a4d6692f88868a1f1b34287535781e64d562718524a6a722444818916a6a325644d9892ca69f0f8c16c534d9d4a4d2e0478ec2a693052485e5347a0264d16846808f239d1aee35d823ca687018c95a5341a36646a422091a0a67f0db4138423d847a1a5299bc3d7266d4cf61a5810aa67743147e1813b21794ce632e8776a5d71eac1bd92eaa66f08e417d82d8a66b1eac36287c4a6671eac97553318f2a1bec40442e387ca1c9c11c82e2a65f1eac1bd878d0d921f1297fc79525fd4cb61b983db060e100a995c0cb0b5d4ca63d1877f24b21efc49ed31d1279499619b926511954c6e0ae8fd491d70f8498d4883910623aa993c7ad0fb220aa992c9b912714c8e1179308a643018c02f81df02e94c7e187836b0f320c9298ec9bd13494c261b387a3261123464cc88d0a637018c929c31124a54c66381880ea62f241c4d4c9ab13514c5611382b8a62722044d74329861e0ca2988c0b51db54c3e39382dca61b018c97cc31125f14c2e3ec880aa613095c3df930791a226644d65305861e0dac19253038e060ada980c70310154bfe37d880a91cb23944d352e381324b8a97ec7950df619a43b58808a5f71e64406490991062422452c9ab11494be61ea838692f726644bd499b8f561e4c1b887c4914726e44514885910a266c3ad52f7816a080476d52f58c6a1a52472c9b911c94bce3f2882e91db22144768336a5e3241c467c9ab119d25d64de8974a4d749ac92c52ef848a1c8c34b52ed914a26ac48352eb8f1a1f12974cf2101323ad2973c76f06a54b961b28257020623444cc88a6a5c7023c75e52e1888237ea454cf3f1e7a110479d4881910222a296fcf2b08823c9a96ec3110f5a1f943bb52db861e0c8a193c30f064d4b5e02f92d725b30a341479008a5af017c969d17f052a3fca966c06100be4b3496b809b25a54b5e030805f1d824b560478ea2a5a7025474c52d19d5e023c76652cf884e3d3a966c06100be3b1c965cea9011a3cfa964c4a5052a1b5437852c7937a24f2961c7d910590b7e16f92c3051e3aca958c06100be4b0496392b1052a3de2958c06100be023c22092b0a58f3d84962c08f1d894b0e14682dea5833aa475284411d4d0b7e02f8ea1052a3cd216ec2dd06920b7a95fd2b901754af65bc854116e54aee0fa8248a573244c44dc99311354ade271850a902715b40974321861e0c82407c8130ebe203a95ac3110fbe0e32947c7ab0f1e4a3a948c311070d298e3d592b494b31e5c4084a5394b2298c2a08a528ce70f0c1f8833724ca2412336c7ab2521102e3d782410c721a4a08ac66d0ec219ca086c115067e0432203c40b0676101a95ac37b0f221f22959c79b0cd14ac684782951f5d218e43183db105d4abe1bc8270a55b044c08892ab82da4aa602f804300dd25fe1ba83fb83aa044a1fac3fb07ea0d4a43fc87f12fd4a9e02f82af0956011403852a5930a4a8e4d18910a5430dcc138929f8692100a28cc7a90a31251e254804302e601ba478c3770f95238648789b5128d0b36166833711c226ac478443b882610ea94ec7ab0a1f0dec3e545078a0e1d8c287529b8ebe1db42825299855201c294bc0eb022509ce11e869684db09b419e8272a51f0dec3e44b99a51e2e645cf852b17414a56065850aa5270df43e5529186fa1f22947cb95173a14bc5cb4b958a6a15045ca528d80c20212945c2450c6a1a4a944c78f0f854a1e4d988d4a50b127432386eea5070dac2025281911a49fe4c98952a4fb103c24e864f0082107a46ec87f11b949ee36c848ea4f30104207841f041249de48a88c792be231a93ac8070eed235e4da88d6a4e715cc24752718dae0b1413d526f8f1a1f1a936c041049a192c103526b8eb624fc934c9b9133924664d98918a4cf1b5437748e3866e238c932c9bd11d9498e46a89b3110d498633b8cea90af0f9c3ec8856912726cc449525f936622b292ec98912be223a462c9a31189496e32486ee92cb259c4b2525989be145a42bc7ad0bb2215c41752578f5e08f41a9525587c2494e3f2838aa4a3133c044524f86ea076c087524d878a06fc1f8472d8f5a1cb4925c2450d31099e075852284bf099c12f8352a493016421e52478c6619f2105c20b042a00ca3dcc7a30f712df61ab836116f9) (ReplayFast.packedGroup 6 0x406a395c72b240312c47bc472b8ace4f1c254805f097612c4257846908be0a7490093c50de2261c4c988fd0e56068c9e493e7928e4f529e4c3eb09624fca395c05f0bce4f24041872b1ef54f2602f8086a78b12c43f88f7ca4030a749e3805f097612c4257846908be45bc8b687f10de226044d988ad240205fc0d19103128e4f12900c5670952017c2f3808701061cae3959200a78f12f42589357213212c42b3915f241a4f0e04b902ea41b12c4234845f053a483492ec17f034649743f893558de226044d988ad26a9497604b9032a41b12bc81085e70e4e48328afc06108d2117c8b5916f1fce0a743f886f11312257c447915f026e051c0ac9103278e431a8afc45f00d200ec8a9446589ae12ec25e84b9096212bc2328e8b244e4294917916b276e0fac0bf81a3034a44b409e8097205e12a49e1915f21ee1fb49e888ad136623e414293e688cb135c25d84bd097212c4257846908be0a7423286f11302261c4d98993115a23f492e805f09524f2471c8e372142429c833856710464edc1f585e102fe03cc9e19053029e4f441dc905d070205ac09985b3005e02ac40191fca7934f249fac4b109723dd29e4c45f08d20a743788987132623f44c089b3115a12ec25884af0ace4f241f58f7b10464edc2f081a3034a1ec49e193d527e70ee49eec3831df94f5609e814f217d4f2625d84b1095e39348b693b702fe068c0d2910327864f16863814327a1497626b84bd09624d5c92e9098a6af12e42588910a4bb135c14e845f08d21194378920d130226cc45684b1095e4edc0bf81a324ba4d5623380971fa204f49e6525d9fce440c0a393dca41b12ec258920ca41f025c818446589ae12ec25e84b9096212bc3f684650952483c23287ed09ae12e42588f75095212ec25884af22be3dea907ce392142429c2b3935488cb119426b520da41a40c2232c4bd0962119484ccfb3012e419a232c4b909621194488d02b012e459a232c29d097612c4257846908ce119422f90991fce40c480693b702fe068c39b8fd1205a04f42228647250a26044c289b3134622b4488811d0006107a84cc29d097612c4257920d276e068c39b809722a6440c8b481472131483604b916ca40b18142c85201804a123a8ffc59123f3253c49751e5930626d4497516189d616d28afd3b7034a47924bfc0e712fd4266234845f00764a1492e8068a12f08e416d501d8f624d5a80cc7b101e6149244cc9a31131258e4d489629cff22b473ec9b3121939e619e82da928326ac4a044d789ae3d8273bc4a900be05c49e448bf936622fa26bd01909ae12bc25b84b50966426480e91611cee02748af4e77a12e017c3f6819b010e020c02a80531cee1fdc73f8e7d241a47e49074e77833639dc73c91ff240247e69cb82d70c46208c43c81e906fa0d4a8b0d1f90fee48128afd1610fee457a84cc4b3096e406402f84d70fda0b9425493c502e24ddc84c93c9a7924ea29bbc56726ed4d569db88230b5a4d5c2f051fda036123a8f2c5670c3e208c2d685e120471ec49aa501b8dc21b7c3bb501989ae406480d809b2045426e0cd93eca12f1fc43f991fca04747ac3fb91e4a0430184043501da1361fdc84b501ba0421fdc80d501989ae4f54811901920394ef69de838311b643b6459811ea03343b43f6846708be159c31085b30b5a04dc0b7816509d64fd480c90eb224200dc05093f300d14fd604d8ea6a7e7221c44589b3134622b444c8121073602fa811d023203b3d84259901ca0474f547b0902301364082811c4b72046026c7d8502389ae1fc425a8477095e066c04d902527da408a903c22723db0c741a951e7927247b425f91e6927312d425992069147228c49c53f182de16ba9f7d019011a424a9f6c623273920a641485e6a7d71f7c1c453e9882e1dda9f2c9b527c94f9e1c183b8a7a7058c9e9806e89af135c7b053e593061bc29f1c37508014f863788981136623549de53df8be6164a9eec46708be26044c489b312be22b4447811d000601a29dec46927794f6e1f282daa7af235444793d6a7b34a1c4c053d780d2001413d53d59e26025c75353d388ee04ba9e8c46726b94f3e3788981136622b49e6c383023d4f2e08483530eea14929e4c073008a0aca9e3c1a3275d4eae4c383b92247264c47e50ed853a0a6c81048919206224226bc4b71d8a135c0bf84b3278a066c0c893ab224626044d988ad21da407604d901ca1db01842338383023e052c0a191f9128e43b29e2c09d1e254f0e4118567095205cc30f85af278617824a7c9b5129d4f0e280852489af0a1426b53c180c24ea400a8082a77f261c93f8592a77b0e0c13e53bb8ace179a9dbc56710464eda9dcc567276f187c2f344d7896a12dc234845f1ed61bc44c3899312a6135c04d809d1e263b14257846708be018404180870042005402a80531d4e3db46fd8dfd27520b5c7b283530b1e164c0ae84eb026e3b8408480d0a76b1e5c40553b382ae164a9d8c063275f029c40953ad814e15cc09753ab88d2117c9d29204a75312a403093a782e201ba9d2c29d0de11c7638e874aa7471ec43d685eaa7431ec43d685e0a73f0d143b986929167264c459539d9046179a9cdc6f127334e144aa539787ee0ff41a9539588ea11ec9c9c315062600ca9c8d25d0de14e3e3008f80a71b1fb4378538b8336178a915d38b2456)) (q (ReplayFast.packedGroup 6 0x4eb247ec31124a923565788afd107a2be2460c9531326244a38ec71d025d22b6456903d02963f5a456c14702be44e2428c191275d1f8e3f1882e90531fdc378471f9cfa23521c5c31107be0e2a26bc4d702a604f40ab8fd489af135c0af814b1f99135e7f481472209117e234846708be1fdc38f44af8f564a4a1c4c311071506361888388810f135c25e84b11d8e063426b84b909620b9441484af010e066c0c891291cee052c90d44af831a20a426b84b909620b94234846708be021c0bf819b0322489c8948e77050a486c3fb93ce810f0634414806109ae12ec25c84b1095e11a422f93c10106021c0108015057a4f4c456828510a223047bc93e11df92146234845f244e486c4289128918323f490f87f3118123f63f887f72446018404180530c46208c84d85e50ade14963d885249183018404180531d1648c43118823213617942b78524917b26ac4bc48ad80c212bc041801500424f4c04382bd278211a422f922f244244bc14e88518fee4f82414c18d09ae12e4258882903363dd2414c4d7031a22b403084b9096222f441488512436057c8154851826e2144814814b02ba3f449d68fc490a304dc0a3815902be2142414c13700c220a4815814702b244a49d790f2905304dc17284af0c42159c9db8829117f079c0f28375080522f6257818d09ae12c4456828500c212e4234845f117a3aa47ba8f79117e3dcc3fb86f11302262404389b312be0af49eb48bf895e3814030846908be18842b393b70bc620a47be87f10de2261c4c4899312be23f444783bd00d20c5c01a803701063b8c010805500a605bc9e580ce917b12bc0c684d7096222b403084b907d20fb445e8f751efa38143118823213617942b98083010e07a40f3805500a60b5c9e5817a917b0fb425c84b1095e3dd49db8f7c915b12ec2588f7a8e3f4efc37841cd933a1d6a0c6c4d7097212c4234846708be07340c6921b244e459c3fb8157053a1bc44c3899312a6164c3029212831b135c0c6920088cb0af413e418d831a073426b84bd096211a4233845f053a119438f909f0fee055c45f471f8e3e12c40d188ad027a055c89348ad8e3e068c456471f853a017c25e84b108d2119c22f88bd0e3e427c3fb88bf8de2261c4c989530b26181484e48bd826e04f40a7815710a3449c9d690f08e3f12bc1f5829d00be11a422f88ad0ae621443788987132623f41dc83810e3d22b61f5829d096211a422f88510de2261c4c988fd27e52146258884f8fee3dca40cc02304491696011822088cb0a740e684d7097a12c4234846708be459483387f70de226044c389b3132622b446a88fd12a611940bf81a32206052c9e6446589ae12c425e9067039a45940c6805f095e169423283b907020e0c88185730e3f04d438ec0210105169609b814b02ba440c9d690c688cb135c25884bb22da0fb48b78823039a4594257846708be164c2f685e70ae612c4881846908ce0e0c214ce390241063626b84b90962244426b84bd09623c540c680971f65063626b84b11e2a4f0c26b84b1039a3c54234845f053a06340bf81a308521fdc9aa4429812e40a20c6c4d7096212ec0e684bd1e2a483c14e806108ca0fac25c82e5095e408416b82b708520634203880f19be1fc43fb9222831b20d4411818d10ee2f5a0c6c17902fa045c2b980a7274617ac09a831107121db43e6852501b60cfc2008c5719c20f4c3d28819031a270c4b388bc88530b9425884bb1e2a483c2579021056e0b5c14e846507d610a40bc8573273a4832232c15302ae40a2214cbd7174a2f7420081b906ea2d920e6c465183218bc26b920109ae11942d28c1905ca101c84c83eb0ace017c2f684bd096211a422f829d085242a484e87f10de2260c4c389b5132623044e288fd10a21c7c2e981cd029e251c82941cd8e3e05fc2f683b9039a1c7429e8c148e3f017c38f8137027a053c82e93af20a51c7e02f901b07711c760b5838320b910a626b84650b4a306484c805f0bda12c4214871d03464f9a38ec14f027a04dc14e83eb0ace017c26b84b1095e11a422f93a30e3a1fc43788983136a271442788150bd638dc9ea8813015602a4292471da1f64ebc898442989ae11942d28c1905ca101c84c83eb0ace12a402f84b1095e1d2c38e817f0346174c38f8a01182a123c214871b182d1c7e254805f0bda12c425781730b4e1c7c3f88afb1b02123c214871b1b0d1c7e90c90fb117e44c238ec3eb0ace0b9420384a900be4e8c5c28a01091e1c7438f86e10bd6022402985250ec6138c40585b4970b0fac0b985a7021a3df43f88c71036a2e1284cc4b11e2938e6006827e9c6f017c4a34c1989ae119430f93f4917f4f4407c88ad117e07322d2c4bd096242649ab861f0962457c9e184b126ae187c8af83eb0ace0b94257846908be0a7492e85a48e5704f47e845a580c2101c81085a5026e054c09e814f1fa24ebc7e245a580c21d2c15b8a7317ae1c7c2d2848e88cb135c25e84b909620b94234845f08ca101c9e3805f09521cac85090a520ce42a42b3829d07d61fc43788987132623f460c8137027a053c2d985af20ba414c3cb80a710161f7c0994c19897212c425e90a10ace12ec8538e371c7212a402f84af07720e041c18c1920b9406e1c0838320ba05ac098472b897212c43958f74983305ac60c8a01026616bc24780ab0f2e) (q (ReplayFast.packedGroup 6 0x13f4992893ea88f0f843f2818ca88b008c113544391da232c12b54418d6a1cbaa18c413286150ee279943aa87f016c1a9543d814202eaa1dc0f9017550e625388070a0616d2939c6d900c649caa1bc36f022526e626389b8a86b2374009543389560abc0228074a8631b6480d542f89560ab4039542d851a01a2a04c793281150ae2899422a853033c3cf80d0a84f1f7c1c554258c4a16ca92ac4cf24a9508e25d8677085550869a9841ea83f1b7436d8776a83b1e7c96d541b8f3a0ca2a0cc0a102822a7aa0bc5130859505614693358dae07bc99a5275894e123c2d986dd24e9504e4e287770dba123aa08c6a91795503e490895aa81b1b5c490540b8d261dc429153cf89764f3aa04c3710f8d501e01682249b0f361c19240d98a2210b2069c0d90032034aa02c1910111500e2ba877692a7201c3ff89c512a61ddaa00c19126ad4ffe1ee8966a6bb05049ae53f589364fd29fec4c925194fee279841ca7f311149fbc64b083d4fd627a841ca7e70f843f28832a673198499c53ed8c6a1a4a9f5d3890106408402982d106a54f9e041805306a54f862718522a7af1cfc33753d5916611c29e9c37f0e821cfc8b353d18ab216429cec55927394f3e3258445083e19dc4868919085d4eb69d693c6a79b0114154806ca797208c2f053c9a70a004a9e3c0a1028a04729e2c7e9071503b607680f100654f0e0c98133031a259c3b693bf8ebe4ef628585b4a76f05c42548072a75f010c03653ad9cfe4a629d3c1ef04f54e7e486855d11e54e762f78590a4e7132c939538b89421fbc378538791e626029c0c55926b74d6c13d5369929a16429adc8df1255249640e892513814d5e0b09258a6ab1db42925335859609ea997c47f0fd24084996c2d103194ca62648057057a022298ec1f500654bd62ae811ea5df056c01b8068a5871bc42378592938f05844e349ab8ae626aa94cc4f508414176023905ca52b265438a528fa4be1574947811ca527497c2ae8121251f003c479528b8aba4a260508120a4d319dc217525d885e1c5448fc995123d4966053812ea4ab0b4c94652518abe26d2923c10702120d4a84fc4c70871426e1698b95899e40824e4c4c900ae02224e3c0a701a126f636982c90e2d26e6342843a936f132402b8082936b00dc84f49b38a5e4ca24d5c4cb27d9268e267909a93431e9c9c3499f85064b624cec79f2529266602f92989327153c5ca498d8f4e491a33fc7a70cfd1a063d386808cf71e9c33d467d8f4e19f220ec40f0839108620784208837103c20d441f881e107a28bc7a90a2d25be3d492588f7b1e8c3de47c18f461f023ddc7a30f751efe3d187be903b1e9440e481f8f4a207a40dc7a5103510ae208842a885f1044217431b86160c6a216c411085921460b0885092cf0c449f549399272267238ec4cd0e3924e625889389217132c9db48d39216234a455c90b115524964d58924920726ac4b749019206240246fc90311bd232648188c8916f240c45b489f9206227a44ac903112924864da89208acb259c2b2494592ce25124b8c99912e107364dc81cc92db26e44db495f937225b245cc9bd117125664af89c891ff257c47f494b9326271a43dc9a310f525264d18948923b268c48e48f3936623ca494c9b31319249e4d989588eb726843ad4925933e1d6a2b2c94b0ac911c64938470924724942384921924611c247ac92908e123ce4908470866f23d419b487d91e60cda009c87d002521ee43d801298af127462b524b82c601bc23b812ea4931eac9b4523190e64c7211ec7af04791aee3d786baa44f139c9c0520f8f5a4b0a906c37b266948063d792eea3cf1ebc97a516d90c24cb2431c7ad10c5204e0318812a2cf1eac94448f18f5623c28afc7af251509ce3d782728263018c098412d80c604b2099c063026504d60318134887b104c21e408180c2020289cc06124a102260308088a20b104c924482b8f5a20aa5bec36316f90e36188838c90671eb4419482d8f5a20b2097c063025d13a620a84e880e7017c039407580be01d2036c05f00d91f263d587c88f8b1eac3e247c38f561f0a418c7ad106102b618a80ac864b0c3c19246958f5e1a52881c7af24951a663d786988d231ebc34846938f5e1a4a34bc7af0d2d10e620984388c77105c31d41f9862607e2041c061010501c602f807080df017c03742678f62099a290c7b10a4114a63d885288a471ec429145278f62149a042c4cf01091da63b4939ea15321949974a2b878a28aa362c6c5251d428638b85cb132225764c9895ca13f0504050935b00d1426636a9284a0bb0d4c084831d019d406e263848e938b15ac4e2485180c221427e6c47308fe16ba7d9c0610322204c0f3802101520fcc1fc80811cfb0b3c1a9499592be265273bc8170e2d38e626685670c424e2a6c3c0470449360602f84a9274d31c6369871698af107c60cd2a50ddd305e3fb859291df0cdc3ad926911dd08ae23393bc844709941a9401b8456006c111408580c2015416a8084982b1e544084b8586d60dd40674b65833e0d4a4e2c5690eed26768f384b9097648a24c4c37506d60352395c98902a61caa4c4cfe7028e440a4c1c8dd116923de19b890b11ed22be4da88ae8e3b01842b981a30e3922264da888892f3085c1364953882a123a4a3c947029605748254947a0aa050c82f491180c6) (ReplayFast.packedGroup 6 0x1aac98451d7a3ae3de42268f5aa3af485caac91d6a037104c80d4b6786322d9a477c63311dd556e02b84c9087155662268f84aaaf0dd4202555581d61492a9bc34b0676044aa85c95f134d511600a9444a67b4cf420248e591ca0c6aa55c04701aa4d660168226a5ab101c1bf52cb897a54da85bc5490efe1ef2847c59f0f2e202283bc5d907ce20c283ad08f20e241d43239076a11f423c325864f216d423e8478649211945fe29294ab0a453306365845a97af148c4c943af87520ebc1ce8d2697a733046618bd3071e2f5a661ccc107260e646614cd7893a124c8174ccb814200dc090935900d133065ea8cc1074a332a664d17f19be33241c78cd6a2ff45fc665839b198545fe1ca83a7198144162df893ea14b038c4d9432781960c9a4dacee31ef226d477e46f5884e47ca166c2350599039607480e500651bb637684630de9421670a844f1be540266d58f509ff71274323844f083d3eee80680951f5d36eea8592d5259536463b08324864f1e7c1934ba1974240247dd8095205d2e865d091b5011e42125d0c09b011a42925cfc29b054245fa5cecffb0c9e41125c7cec3012a3cea5c4cb89205a124c8094b89893e12648e745338a662e245ce8b8b0a6a2e3a5cec53d0a6e36525c4c5331b1e2e242a78d908a6714cc5d08b9d0a962e7a5d0c5510a9a36ea299c5330a7214ec5d04961a6c62582339c2eb045e19ca4dac4a513691a2e34591049a970ecc1cc8d4aa5ab025496a5089811a4222aa9c4b30bee136aaa8c03f2a4152163c094849b6311246d8554f9b5a329a72ac4471f0536b66d58dad1b63112c7b84dad9ec236ae22484531ec52e6632386491ca9264e5cc89931b5614dc2988db09b5736b42a18dba932715244c9853d1b55029602380d301a20c3c052554d8da612d4479554b82fe14442e65549853e1bc22dbc559096624822d8c5b108ee16daaa3c7df1951551693f8596aa8715b40b5806f0b660064aa0c13329ae04baa9fc8dd04f954f636b84a5052a1c5c0348891132d4e46252939100d154ee0b28812aa73144ca9bc04f085954d694580bf07361652a99c7f70b294f1e2ae93c6aa6313c49ce407d9182165203dc07d00f608aaa97c8b712ad54b61c1892b11be09f2a95c88700d154a620e88c10b21549e26d9525a92624baa91c4ab25514f0e9e1812eaa43124c20e551f8daa09fa978c35f25e154762ac94c4a8f312aca3c551b8442089435f899aaa3320c4415833b0ebe1f1aa8bc77d0f7154562208f7090c71f642e8886292d3040c30d88ab12d1544e2b98130aa2300cc9c9823f06a54bc612b87dda5e20fc23edc7db0fba123aa87c3d11035543634e898caa173a64760809b1d8d542600a80230451541e16b819920415416162827caa07156424a88f4aa0312a40b885aea9ff1e043df54fd87aa0e22a7dc1df08094ff602b93fca9f31f3c40d54f790aa0f94393920ea9eb1dfc2a4810126261ef2a79c75f0ec61744291834b105d53c63908830a9df14bc4b754ed8a821ef2a75c79926f9367605a81009953049c1c54ca79b3a32a4653869d194936766ce86ab0d4a366a6cecda30d423672a74c7d9105d4f7e2ac93dea9cf159c265848ea9cb17c426d54e3855201d2a70c60709b5537e2bf86ea83cb058c0f254dd8b5e16dc2ab87ed29b723cc4c086f0933301144cc538389024e0c2f083e71059239e46888e6a8f751ec92c54d9826616d4a6bc3df12cd1d660cd81e88a2f1d6428b4fb382ca3eca2f1c5670bc553560b2856d0b5d534e30f93caa9a3010c0b98074a99f15cca66c16724b1532e0c68134a99305c4a1754c78ada04ca0f2c19503c94f2e26593caa98b11c493f858ea98705840ca9258a98313340cd8082a97f4e74a5ec55928ed52ee0cd81e6a9730af481054b791e624b2464c8c9131552d640285aca967247449845e3899a178aa58c19b213552be49884daa95b187c2d951fd882647f293bc0410c9649b493b841ea957131421d4c57881e315aa54c573035924460d18910a92b1e74a4a40a5814a0d4a94ad29511e9529e9ea8120a8a70af4a2954a5a81e1722a51c7df0711528614c86d3270e51d2103d277040d527e1449098a81b12eca0641a5834a020aa4ec4cd0105526e020864f0841526636a88f2a92f010c0b3806ea92b087496d54938daa24828fec4c723f9524636a828904f5523e36a827aa0cb02ec3f69064a913126ca44841ca91b12a40b5806ea917126c27a93f5291323049e854878fde182c2cb548586ba1eea62bc64718ad520e38f841ea877028401f943b28ca225c230925f0239520624e841ca8ff16cc2d787970fb61ddaa27c0a1289d51f63f283e1105951ee1ef8132a7eb00fc9fa5479855a01c2a3bd27f08e148162779204a8eb193ca38547381e6149aa38c6d30ddd238620e88e10aa951be2ae944f0bea497c9b4546d8f2a19aaa35c55f28d312fc4794e7d810639f4946546786de0c92a32c4f328764ae420e5421a84201a2a31c89f12ad51861ee818ca8bf29443558b0c85ab0b5416b8352a83f1404a0f545d834e0d4a73ec3e31cf9516e2738524a7a317d49e8545982d2515e0538132a8ab123c09987e70319514e0bf8088a8a30844019544f8306157c08e544d8dae09eaa25c4cf01055126029805506a549a625d926896cb06845b2493b92e224ea49fc4df0a2e)))) (q (q (ReplayFast.packedGroup 6 0x2b6c4678af30bd20e5c55e48cf80c64ad456d839115051f260d9806305561f245a8830515e60e541d38adb2baa2af23e4c703036517a61b584838f324b6a17bc86906ee49ba0dac1b3091a11ec181870b15060bf45518063256a57ca0d9c48303660bdc57981b50376071451c89e101ce17a20dac8eb119e120c0d981b50606017c014801704523f7c0148017150608a43e448eb890606cc17b8af31f5a0bbc55181b52bf200a400b8a8304522b2496b48cf83f6017c46782b91505233e146828f00be3aca17bc061266e2a8c02f930d15b60bdc18082b6836b01840da8af3266e4c345518adb2bae0bde13a8a8285bf031408741b5abae06d4541424f818a05d20dac3ab07222d449a18ada8367120c16f81b315e6284451c8a2b14860b7c0d98af3036a2d440dd8a5d06be0bd402f82b903f60e5456d88eb2ba22d54551883b045e0fc448388cf049d06d69a18adb036a53ac17b4a1180be120c16f8029002e06cc5798a112629290e02f82df0052005c98a4a1194864dec56d81b501ce043c06282f7872628420dac06313c207141c18ef283672974031805f0052005c03095f703f6089c98682b715b60b9417b830d154608bc1e481b314724d9c1ec81a91656036c07387a913c20d94932958283674c3456d8079155e06d40de81b314c62782557c06300c20e0c82c4a639672284406293208f930a548a2448394c62c6c5a6848306f60b7a241cb1b169a298cae08aaf16721f24541801f09061b1c35b8b0508764ac258dcaaf16724b3453195c10a9e278429a8b2b0a822c6c075957f157a2a0caf583a315e5298e02f8a6305711f263e487911636117429f8b0494c74b34ae08aaf167200a400b943f169a298c11394090f261d0caed4a6384c6298c22e8b04a87f4b34ae08029002e153c29a854113c22cac58d80eb2afe0c0c1134a638a9614fc5a68a6316354f2636a81ef27921bba9b7c54f16931e04a1f4aafabda2abc0ef81d9142228e496682f715464c34afd8ada955f57b40d88af32bf22a8c1e182ef2bce29749b7835f2b822abc41a874310e221ac42f83f1169a2d445aa8907120a1dec3e789a926c61eec40e86af0d4a2c145a4845b08662cac2e2853d1472075c4f04aaf80be2abcaff8f7d011e3adaaffc0611da92abe57995ff16a2211441d8b4d16aa50244758aaf157957fe9a18adb07262844afec5a7101d57ee031806100f2046475d55e780be0c0c15a82132bcd57e602f82f9056d4d969b294f8aba3018cae855f780be0ae2af6d5ed259957d61f28830abdb57ac5798a832bda0774afa55ed95e657b451c81d32beb0ea450855f384ea2b6aaf8c83b2bdf1f3c40e55ed95e605fc0f195ef2bda0eac4078b50abdb169caf655ef90d657b61d58b50abd70c1c16fca8300be00a400b822505bd579eaf3805f0052005caf4c2b70451579e02f92d7056a2a0a9b7c05f056d2b2617482f305e22a8c579936f14b92abe3f6839b15922abc1d38ae482434a1c92f827d04f211bc0068120a5db4bb407f4a158d4a2852af2c7d71039578e3eb85c1103957863c995daabbf0f6420247dd86be1f7412855dd86e20c92aedc3710f9157661b8879325b5575e02f821306060ac2aead291071a0cec3af92daa60b1e7c0669304aba71dac33455d187ba4a42ae3c06300be571aae7c76d1059571e0ba81dd2b8d573614a95cb894a01a2ae3d5c702f557260f79278ab8f0314245847b06de0c94a75879f0b5957163cc83249fa705147e955c3a546248aae0c05f00c23aac7b895bf811e3b22adec413082a555242ec37710ba4db2925c19102c6492c037802108e6020a336c7910cd92096412819d0bcd56ee2ae8383031e260ca8255b9869e0b6aa85d50b0f7556de0f79270ab6b015c01955b38aba0e0c0c7800d297156c6243872eab5f06840539454aa0b1b5ca8255ad8a221722ad5c34f04d156a6266819b2781569e1b78320ab4b138c06a45cb80ae24d42e5899508de1c4aad1c38304fd16de24a85b6a5270e0c36b9292ab43046c0db83b6ab3f47e42c9559d8d820452acdc2d327f952dea5b84daab3303642f55015852240522bac0a726ae15d44099597a85214140684d7b908235ea40cc0151031565638a899791be265a236c6350d2111ae46e9414801f11ac007846d031e0e0cac9c8b52b23237413f418f8706052c09040a98152063c097558f86da0c82ac6c0571371559e36b9566a143199c32f87768d671ecc4cd86b30d62092c31e801a8e33020c946817f057a42822e5c4c9126a24b44ca89270b96171c0bf8511011210f415e86750e31562e3fb86d32721562625a84932b0f4fd49ba94e0ab0b024c768558386ca093aac0c30d079623daabfc36f01960442abec2332af718cc33f55798daa0a4c1c1847111ea22cc46e81212aef0034a8f55758aba04fc08e557382ae17d460bc5590942305aa5cd25f250e047c13c817f297155c68f286eeaadf127c01d841caadb129c24486f70b6945863f69160aad70f5c16d5569810607a40298055272d52d60798522a2bf1ad48af4d9d832226da4b7c19b136d1d4e951841a89ff159c30f94b489f713fc3a984fa865b0d6c6ce410581c625ba07fc105065a03faa1fc35d0f79016602c943eaacf205c389556593621efaab1c4bb08595586128955fa60e1efaaaec4df09f9239e473831aa42f) (q (ReplayFast.packedGroup 6 0x5ace1c18ccca4d7014493556b1857a5a8ab57c2892cf649c431e81ed056e0892b56c00b14b95aae0738352ad5358844965269923249a2b53c2bd2d215a9693e891511ba5a8e36a828f274d5a4632386d505125a440028c18ad432d949d8569fa6ea49f2b4ed27d0c9e5a2448a569b8da63062b4cc55d2d2f052cabc56958aba598ab49d55326ea56eab48d49f27b25242b47c4b30bfe136ab46c3dd05b54ca60bf9328ad17069c16b89c8a3db01840b493b1014e035c0cf81a123d958fe264963ead134e14b3d5687853a20a2b05c4cd0346582c09a568588321652b41cf2b28ea3deab3dc28924cd59562ae967aa2bb59548ae9681aa2a3d82464c8c90de559fe44c88faacfb0b1438b54db8da6536a9d5c29d0fe24eac37849019202262ab3dc13f0b2159e63fb94c4acef52347b95675a8ee55caa5ed4bd2ae559ce2af93d4ace3157ca50566b85321b54b3554a1881e52829b4cb2b129a55ca2facb2b0ab217d40a884f526d159beaa6892c84470974111566bacd65972b36c16b257715b42da515d88821134b2a91a7013a4572343c68725754ee67b993b91ef959ae9ec93a6acd30a1409e83832a0a260cb0c5667a70a1bca0c1c1830abe172260bc55f27aa305ab32c4bf0da612742078f2b1dfa51d4b0f8980a73755cc3fb939aacc704f4abc53d182a213d49e8565b8ada04c2a52c5590bea5292b2ad65b2ca95986264805708761a24a1e565f8ae657fab2ec64f05321bbab2dc4c9087e015c21d86892b1a50f64db943d27f9595eb2b96599eee11147b05657889e11047b45655ac3a113cb2a809d1e8d406e254901aacab3c542278f1caca73b8c2798f70ab5f15b4ad754598ada5162a28c21f28a1501e00c9406aca3098418e801aac9f05f4aff8178ac9b127c01d81492c92592e9408068834b014c0d256498aba05242c95647804204d2b22cf6f0bfa3d9ab21c7ad0f62066c2f553eb808e4fac00d95090452096c130963306264f9a9f5c30f063a4fac1a78e7d80aa39f2b20c057136e065c73e563f8f5e1ec402b843cac7b0644098556d894e55b4385563b82be05648645639828e056476b5637896a183426d53bf832221442b68165102604c401080ab2c6606344b393beac6b0564279935380d24d4c20e55d5893e00ec0a383832baa01a2b19c2d103320202b18c55d0ab23c0a73fd3f51cfe4f1a91fc4b5096648fab17c4b509623db2b16c5f10c0e3e6ab15c4b109663d9ab14d3f526a64bba8b1c4b50962458ab13c4411e25081e0f78206a89b07bca265413894e504ab12c4b509b5588e7718efd182e3dd2b10c4b32c3f157c479561d9ee211447bb561b9eea3deca34c5590dae51a2b0cc55f0306047ab0bc315062204cab0ac5ff0c264902b09c083033e39f2b08c15f00d1583e26681a3010558360b281911026582e0108082a80715dca01560988ee122438555af80c24ec40b495aeac0f064c531905cac0b13340cd9020ac0700740188220ac0314942f555ff814e04d2afdc47309021c2aafcc3d512cd57de3ce92daa7cf4e249f355f38f6203cc1a955f186d6577aaf6c93509b557ae494892c9cef12fc73b55bb89e6554228ec0ef0a39081e02082068aeb05842ba529382964a4aac5c2a72b1519ce1af8672a75b00fc9d65465807e5192ab3c2852b75552625f956699871294aa443af875e330a665c1411995553624b954ca9eb0da4a7a55038966540aa9cc4b529c14f3e02093cea8df04fca37543b827250eaa1fc49d287d4c5624d9314831f15740c748258c462092007c011001d12f625e95389cab112472a551588865452a7dc36b29f553b63bf94eca7f301049fc5475893a51d294cc03f25312af61ec8abc947314ac51c55e7878e57c2af2c3cd2bc955f6350957c8d17131c3454cd7893e335aa4dc49d293553fe1ae94feaa0f133ca8352ef89464bba4d5c19513554a2e0a2928a93431a844d04c19893a306420f54d189525342433c86724910c9e1b78326abc703ac81152278f62489a906c78f2419576e36b827e9b0f361c00d501b8ada406aaebc44524d1575644786d72b2157462b681650b65571e4c086f2ab2f15642e455838fce1b8a28ec0eb0a3a565aabfc4ef088655baa6cc79d0cd1530e31085ae926f227c49b53b182d24ec2a3ac29928e9529e24984b527f2522e9ba84daa89f0544a45535da6ba13cc45892a32add50fe279949aa87b0f8c16d54178cc608929f4c37d0f8d4f1649784daa73b1574902c49b24094dee2788590a6cf13142475343888249f299bc12f08fe020a990c8c511b14c7625f9294a62b13bc9ce530d8092297296bc0c300654ac62cd848ea3db298c8f650b7891e416620a93e89fbf006400e8813034251527d6c4a902e6029c2b694d92999305e09c944e96ab0abc3854b5182ce24425a6c13928792ce63c887c2965710442ac84b911e52c6e2ec882e960b15cca61412b82564f12103c207083d2bce271852095b71564a344ac9889249a255ec1d52aad2abe1c186d7294d2a8e2f8954d129a305a541c0a70259298e209805b2639297625c94169487018c02f84d6947316fc08240cb8f3e032ca334a2b818a571a508c77d0d5627861b387ba91d70da485b48cf879a578a3e4c0f3035d12360708100836b1b2494e41b3a59a06cc246847b036a1f243858017005208945418063256a) (ReplayFast.packedGroup 6 0x36be498955296df522c9fa4b6981960c943cc85b0969b018420984c927fa26dc0cc93892a220914913843c929308e413545558aba55e207bc3d7080500b68ae802d01ee155247fc49d083e208e95286f28d0b13aca4045fb8da612ec47945538da612ec49040fb89e62d3207bc40f1ef23c5479f849d1ee203dc7bd80fb1eea12fc2fd86851ee6156427785528d0b3cfc07b8f7b01f63dd425f86d3093a103c71b8f3f1e2a0fac7b88f750bf63b8c086894901f2053c0b58b6916de147643b840681f703dc7bd86d31ee2127478a840f01f6000c01f8ee316a23bf471b8f73027e1574902894d24be23ccaba84bb02fe26dc7b040fb81ee3dec7b8849d1e2a03ec7b984ef0c0a520448a8913270a49fc96140fb8da65afc79580451ee23eb448a88ff25a903de7b8849d1e2a103c26780f7000a000c01a803f00823b8c79580fb1eea17ec71b8f730ab213bca378efd02ce154c25c8f6100ae5bd494b851d27c1154e36a967881f72d4477e80fb1ee615748fe82c1929a0afe92f818e81f70a2436a938d11f24a1cad140f7899e3dc424e8f151046119ca568f75097217ec7b080572dea1444a2e8ee32b665204470891501ee03ec9c288dd099e3d8402b96f52b66489c2098061008600cc0f68f711e2a3dd42fd870d1bfe380ca4f94911eee0af415f82c10d0a272443e80f312f6148c34084e31b5e154c31455b380863dc427584ef0aa63dcaa56cf71093a3eb448a891311fe49fc8fe8f73271a4eaeb448f2aa3fb48140a8813f1dc62d4477e4823893a4eac78a88231eea127420780450daa47f448688f32c3e1564b3b8efca3fb3dc424e840f290213ac277965323fa3dca411c49d10464eaeb4e8f2a9047133c7b8849d081e1b541448fad122a24349c288ff11e6155c9c68f730c0a15749c58efd1efa068c5a888231dc65bfc2f5538d808a4b5696a948d1df94b561f584a905121b5424e9465027a0e0c77193ab077205cc7be87ed29593eb636a8f71093a520427584ef2ca63dcc5a884a90ace05cc7d68efd07d604f42d793ab0c3e3df27d6cfad27b947f67d696bb1df925267ba8efd2ce6588a2c7c29d0fee536a2aacea9005b4574b6d858f2df200b42aa46878da61a1a3adc5f10ab2549a2b2c5650eb51556249840f1e1e3d2c25a86d30aaa3d14b47892f125a235c487961f1dee3d04add8edd12922b6c7a14949a9a23eb4a2c828109d60e04a4080052bb5155625a84930aaa3d0c4a4892f2e052526369856709264dac46b890f1e8256ec76e938d29a205cc27582811222520477b80052ded1a1e32796ce8aab12d4249840f0c12136c497892d121e5b449fa8ef716a23b722a9c173252d147e0a595b2805b5be42c796df005a3c9493e891511ba060eb5893fc805b015c6f68f0f1bde133c249840f00c2011436a802d1e8a12cc2ff8f412dea1444913945d0306298c76e8ef702ce4a5c2718523067e5a8428e402d80ae3c3c26784931e825bd430785110a3e517476e802d1e8613bc2a984db27fa26dc15e817f03463bdc0ab82930455154e787945d1dba5a2c02b8ded1bde24bc498890f1292106c2a985550c8e1ecc07a8f4704461a1c39b831d25a900b626780572dea146c28f968b008a37b46f780610952159c0b996fb23fa117418f85030cca088c01656df8b1e3c3cb7c8f3d09625b7cb828f24ae0f144ca2e5705a4fa4a8c49884932e055b7e7878f3d0962124cb6f97039e82183c26d570182ae3072b7fc51128b95bf69fa84f502a25516aa28912adbf1b540228f3d0962133c249840f125e243ca4996fd1e8a3d0422b95bb2dbe3b72b7ec92d125e16dcb0f8f43291a3bdab6fc5572df63d0c2ae96deadf70184254817312223bdc1c1813d140a300c24787e707195b7eb6f8ef6adf3163c7a456f78706576ab7ac4392de710f4342845c8d1f1a3c21e56f1827a0e0cb0c56e188ba10ea94bd22701ae03441b79296a71b5344b70828127195bbe31e8c18ad8707dc31d53a58daa4e92a55c4eb2955163e249809d1e3e163cb4e8f0c8b1f5b0c2c756eb96a23bca2c7cf191e3e124cb758987270a49fc49a87f71e2e13bc30084db08ce163ab76c1a31de55bae14486d510515b8e2f88f1aad873c7cb768f212dd61b4c25a829d09520114249840f00de04dc0b58ef3058a02841c196c302423c6c4c0890d0de25544add84eb2dc55bb602296eb1e3e1b5414e84a9092600fc62b8f1d00de04dc0b58ef307065bb439b8f22addb0fb49d556eb9c6e3b62a56c56729595ba6342843cadcf1fdcb72c6d30de15b8e2b387ed0fe216b430f8f88a5870a743fb815725851b9e237890f129e106c373858e805b00b411356e1895205cc2da402d805a035ab6fc1a32999515e0b39456adb75b6c75156dd92f626b2b6dc09d1d3d5b660e6897713415b5e24e969d23215b562098454ad730acc03656898c9e5a22a07c1a3136d060e2af940f0305517607c96b88d0f0b5489c868728b95196050813928c95b4e001925f2ae95b462ae954cad9f0a8c60c56cd8c021574b37d66f09b55b2e36996bead93141406a55b9869656e2b63c915270a1bb2b3dc6d52cf630644c08005250e5242b62c3d908015b0e2af8aaead83193cb4d56bf8082193c14c8c18ad7b0c3c1898226ad77157cb31558f8426563ab5cc03f09e62382b5bd5bb27ea48d2b5ac04127ed))) (q (ReplayFast.packedGroup 6 0x5304b388e8325aa127420796d71dc63a0436993fb2d7e2434a35918c9d0700b4b11811d002a010c022809f099e020c771817f1cfe3dcc15993b6823b027c0169623023a26dcb3893a91e7e127420780872d323dca08ec11d005a066cb3896232752027c74191ad235e45ec8d8966b24f93a0e016809f2c4659c40bf811d27523a0c73f968b1dc5462624e93aa9d071274b4e918a9d031274b4e9188823b00b4b389623013e04747408f3e823b027c0169623032e066c0bf9671093a4ea4207811d0aba39fc0a587f724424aacaba80572c7e50f49ca833d16993a060cd849d2752103c740829d1eea3dcc2af814b0bde117cabc4e81822e06649488085099e05fc7418e8124224f9c73f814b0fee0e0c877816d248e0c740698c0f25362962b38c09f1ef159ae489927f02964c529fdc03f27f5588e04f8ea8ab334e14a385575aaea46dc8d284bb2af155d60439578a5ab127420791b122f646dc25f92d4a443435487990f9053a12fca6d411d893a103c8d7921b2442157c36984bf11ea24ac46e88b7023a43c40b6806d050254be1c19504823b02840a1811caa4f00349ad54e5a88e179aa56c4cd0336022294ac6d327ea4a94b4346e7856e088204fc02d0dce027c2268f410882113424994e5295a4a5402291fd23ae3bfcb448f871f0259c47965295889a1104a5694e5087e124c207924b23ae3d8c77f96891f0e3e0402b84c927fa10ec2af86d3057a19d494a55258eb654bc9e347158da61c52a72c441089e113421f8f832b1a3d8aa56c96f1ec54b562af86d325a94e2e9fa88c10eb54cde0bf89b6a3fb005400c819102c64cda709c6d51831078e0418021019e0dac0f1475b8aba13d40a285908b930c74069409f805a1b9c249840f013e1724b44875b1e963d048fe8015008a53047928e131e8947f692593a91dee5b347a1475b813e1724249875b002a011402194c12cf247f4aa9892f121e49f4add8edaa3fb3e1cb658f2c8eb7172404f8493081e492c9d4875b23fa59dc7d69297125a3bfcb688f86a3fb492cb4484cd033625bca6096050092015415e8493081e0b6c1f291fd0aae15744128f091dfe3bec785938b2c6d1d6e9d4924b0b92027c249840f1f223dfc78086d3295a1d6c7c554ada752172404f96890926103c266819b12de53040d296051eca012402a82db06760f941eb938b09b617b40f485e708ee4ab29c5c92f125a524c48c85572b31172604f84931f465a247c285c9002a010ca608eed2d263e5a2e4c493081e492c9d48f071f1e15742e4495ba6ea54822e4c6010dae52da04fc4cf013e3d242e48015008a4a3479282bd2d4917267a0924b27523bdc7a1855d0c02172402b8f3d0962124c20795268b93530494b8f44813f133c249809f0b92005402294c101064a340c882bd12b65392709d69f2aa5256e249840f0daa59ac7968ef50eb75aa4aa945c98926103c9d4895b0092015c22b80870b921d6c7bf8f652aa652cc52e45c992b6014c011924b0926384c249840f27163e04b1885c8a717581415e84930daa0a248fe85570aba268c77f8f0b0c024e2c9e2d1e509b547f614486d50926103ca4988f326b624bc4c0890d000a136cb3993a49c274ea492580852a0e133c7058e0f1efe3e2c78093e72c0a0af4b11957504460a24b3d863d044e4a4418e83831dce141c2798d4292b74ea49258493081e530470984b323fa58c44ad51fd9efe47f47804e13899e4a3415e8083032e05fca6093a924960214a838f031c2638447c594ad29ca0a2473f93e7044659ec774863d02da4d6682e831d26b1256ea928fac8b93524c30093c4813f133c7c2809f002a010ca6080831dda3e5c0bf81912b7612cc2fb8f07121a157c49396b90b91027ea838085099e386470d93e7067e3e1492593a91e0e3e3c2ae96b71f2e027c010804900ae5a9c7b5891b14b9027eb5b8f9709663e149d48f8f0c02133c041817f013e256cacb96b98a225bd42898f6aad6f3e149d48f8f0c02492c783855d2a0e02142678e191c364f9c19f849312de53047b5802109624f14b53cf851f1e13bc3008e1b1c32124c4a7890f0b225adca9081371dda010482e8f34ad1705b4b5c5689896a12ccb17896f1f3159deb3b84b51f3159e679896cb1f3159de249840f1f323c0c7c586d3058a1574b68828926b6243449694db000a136cb39c5872a41588eb358f2eab671ec43d685e4ab470214a8384cf061e0dac9f355759f163e34b539604a9cb59ac79854adad223e52a4fc2c50dae51be0f7935a813f541c2678e191c3602149f388af121e4fd4776804302da492c0368f07067e0acc0b68e1b1c32417404f818ea8bb124c103c64b0506081a373c6e7271b113475546e78dce3a8a96ad5c324f94b0e3fb814b0b2545761c18bd48dcf00b47598eab0dce3ab48ae8ea10daa5afa373c493081e180427792971d5e530402b8ea70962136c497892d121e1b9cadd8e9b160a23cc2ae8e9ca52f13bc3008493081e554c49786e70b6d45767558dc91b96124c8ae80210092014c02a80571d4e12c494b891b123a243c49895bb2aa6136c74d8eaf0c1a05bc26685671d6e209482e529794ba10b475785111c7145767558493081e457474d88511d3a530475791fd8966554c2af9524a2bb124cadd92a31262554ca608eae9f5b12cca724e0390b2483a6ffc1912a75) (q (ReplayFast.packedGroup 6 0x30649518469295d1a1634289c7011e489a4e3c685213200ec24f89c7231242724e3c49f1d9255bca6f4685a13200ec24f95a52c6a1a140838f7d1c021b547b88e050e723dec3f8962319ca1bc477e8f7313022c149ab89191eea12f47b04685ab4a011c84c803b093e3df436a96230fe23bf437889c70d0a2612b1ad5a51d8d489e01d849f2ca6489c77156078ada02a49abc16f008e018c2b69357014e581ab11c7f1028e4e42b10c92f26d65b92ad2c08f21321ce4ad28ec8ac2324c4b1b55a5893e3b547699599ac6e562e497936b2aff1fc4b72556f922a4a8c9c289311daa18343f884db08d21bc2a6fc49f27f63ae2a55c15921e9426684c87432c3a00ec7bb86470daa0a5460c548ba91607aa661ccc3083d522e07381e6a133023c84c530d8da65894a6f954ca1331d0c14a930d122a4e1484c8ecea61b00ec7fd8ecea1df13bc27a90eea57712c4226849f0c02522cabf5271889a3b2284ad4030269424e84a909d0886424a84ac44d08824252913d65b290146b601d849f198655fa8c4d63520a539e636a88fe99cb057cac54cc3922e2244b084685a5461a125a6c383028e0484a9548e180ae10e2373cf7f08863d92111c03b0b5a16cc275813726a5060e77784f51f2105060b492ba813f4dd4b12402d813e3d2404f8f41005a0a54373802d013e060c226849f00763b74add89172546224449880692aa604dc0a08f450e3a3bda0c1c02d052a00b404f86e704464b54226849f00760194792864f24fa5a6c48a890d122e3d2c46e8919112201a409b81831bde37b4a838085248e133c9f38f3d08ae238400a804903c629748c448e19e7a37bc0428ded099e541c9f3833f29823d1429382b50a263392111c02d052a011c373844d013e00b424f803b081e330c6f78ded0daa315c7a388e100ae25bc4db8f450332065c0c88223169a3bdc18e81092c42243473c48e1813e330c016803b0dce113436a8c571e8e37b46f78047093e103c79e84b111c2133c042950727ce491c18e82651cf2243448b88f31122155c0349401026e3bdc0f196212313066c7a24e79893e00ec20f956f0c7a52aa470c6e7013e330c79e84b10daa37b46f7844d005a127c01d840f1cf22454486891725464e14479889112621bc403495530b0a3d147a184cd033653040d29605004201544704e799986027c7a586d30dce3cf4226802d007655bcabf84eb1e86214477b814727221fb43a586252879330e373802d013e4b524dcc6d518ad26d6b58960491c305bc310905d07ae079a373c09f1e7d15d648b889105ab054c03440d9893e00ecb1a409f813e3de4b11809f005a03647b885752ca63cac16a949a8aeb1b9c79588e1137215d2470cf2b0c9e127c01d9683130a4a8c21084ef1ee625bc42891ac8dcf5a047958575a4fa0b568c4891481b3027c7b8809f01b200b414f962305aa15d43738057099e26d2373c9b9099e127c7ba8ee31ec24fec4868919261a26d22bac04705aa03642679623013e380470280852a0e4f9c923833f063a15d402b96f5244e5694291457581b200b404f962305aa02147008e05099e541c9f3833f1eea26e414f806508ae3d842938513056e339216ac09f01b226e4267802d053e588c24f803b00ca066ca609021034a541c7008e05002a008c15e82d52d223ddc11185751dc64fecb1489171ee62244b06806902823bf22bac31d0dcd036604f8f71005a0a7cb11809f093e00ec20780d90aea5a047bd84c90da651c44c08985254610842778f7312de58347ba946b1df915d614f849f0076107c48a95991ef50366016829f2c46027c2ba8f7b01b25a0402b84c91369036614f86d301b2127c01d840f1dc63dd49fd96292cca24547b98efd11ba15b40b2963d0702541206cc96f053e127ca608f611dc6012425d93fb2c5224347b9891901b238e22bac09f0aea10fcb4096612c3915d604f8f7b005a588c04f8e79198626dc023849f0076103c49c8f751ec2144c9388efd10a215d47b980f509de17bc47052718da60a7c2af85531256246c46f8a5d001649c2661c02d2c46027c4b78b05053e127c01d8efd1ec2330c9c9c14700d1330e5828efd0da6127c207888f110e222c9c285fb2546330c2ae956f0fda3dcc2758621287939e6323809f1eee588c0cb819b0332011c030966b0826015cb1f939327fa39e45a6566bac46066c016809f093e103c49c8f750322065c0cc86d3008e01947008e051dfa088c2af946b1256260446f96aeaccb0504a35952aacb7245c448815900d1588e04f93ab005926e621f89b8ac3f0e04a2c557587060482488c169122155763699284aa7f0594b2d553389ea1564a99543d82de16c29d6c1650ada58f24dad4c101063dd40bf8191136a157c77e44b98972587a9d5c0971e2907de20b81f70065463e3278647231d4e56369924aa63b1e543384961903a258430b4715896a1c52051c0a30142159296ac0991e1d228e08088a32ab904761b58352813f026c016c40f005a027c08e843f2c463a0496a91d72d023dec24e8057099225bc21d93fd0da619d415e8f7524963bf296ac11d087e027c4dcd68100ae26e4b0e529b8aba4eb2925c55f2639488602b84c9087647f69fe8245287946b67bd96651ee93a0ea9f8914823b047404f802d2c463bf4740d1fd2495047604f802d2c46047400a80450086) (ReplayFast.packedGroup 6 0x10ec7cd81910cea492c785471f8e3e1cec4c28193052a1b5482e49858e721c7e01d82950e3e261436a8c571f3d261638f81930e863e9a38fce7900161c7cb0293fd052a24e40059605007630644c28191204211cc23f93bf28024e7a4c2c03b1832127c20789849cf3002c38f960527fa0a5449c87430016581436981931d0e0644810808108fe0084a008e789d0f127c2078f9b12963c2a60cc6d318ad1f765a68efc8e3f064c14a871f20e60ffc0058e8703f60b3c15e86d303620b9401d82f905fa306431e86471032530484e869708b233ac6418cd904661f741e083c7199a4fcc678509d801600ec24f89b703222d3478250738da6417601d8c190c8e3e82743c6d3007658d460c471f852a1d0c38f4e859d0a5832677d46902be54aa38fc00b03260af438f8191007633bc67280211f26020c742c473277d39e601d849f081e3e6c77896292cca3e4c6ff8f0a99df002c15e819300761c7c6ff8ce51f2526465a68dd88e3f00ec24f8b4d1e151b9e93e871f2899160e1e387dc8333058482e419383261b9c0cc961c8327066437382950326002c01d89b921360644839912a83271b9c7bd81990dce0a544c8800b00761b4cb4d863d0c8e064c8f484bb0b06487484e962321ea214489541939d0a3a1c264896f27fa590491282bd04c2205c25f81932a79264601d918f2d363dea373c1990d0a0a54373800b05a658149fe962b213606440cc803b093e103c36a8c57130b3e54782894b8abe051cabc46e7906a1b943a24685889e11347c145cd86ce55820ccc5cd0332002c37386851c2610fcac6921a8dcf384c4b7894a8b071fbc01d849f081e1b4cb7293911302261447992a30b0652022e6c73903320a54373899108ae1fbc2bd88350dca17343138f990be6203c6cb45cd83320a542e687ef001600ec677863d1cf126463f7800b12de26dc9fe819105a63e642f9964d1e111b9e0cc803b19c917360cc800b0b9a1b9c39c899095b7193c47f49918fde429c79b46e78fde00ec24f840f0da65a6cb72864f272226049c2813702922b6c49a8f312a721c7488745cd83320a9479687ef0076127c30184ef2902019caa24199833210fc00585cd2b1a384a2e6c199087e20d4005849f081e1b9c4a58e132436205c26489b727fa015c470843b0da612fc0bf8191057a144433a8e772496264477e895d0bfa173290dcf7b089a3e1a709d5152d0211347b1494b9eea21362268f808dcf25bc9ac86e683331ce414a803b1c26002c0cc863d19de0a54a558939109a3e647bd849f291e24bc3f886d527c92136005819904c60a5431e883519de52ac22b89390076127c36994df0fe242749c886f11302261c494894b2436205c38986750d9e1ecca049519109a0e9469c521ba43643cc42896232251537e24f94df2b16523aa6fd5991f0152ae005803b093e1324b1f89b727fa064415e82f927d6537c36994ab213a588c85f54ab8da612d4a55948f2bd639daa55d09d1dd133be13194c12c0a0be440c41998e7206624dad63726ea4fea0ccc2950016127c0cc89b5106a002c01d86d32d36193c67794ab12723cc4795849f081e17f426d8f2d1e5e24bc496890f28d64fec77a88511db533be00582f927f9066614a800b093e06644dacf370c9e49f448a92a3270a237449889b51f323dec2fe956e83330a5441a800b00765a6c31e864f033233bca55d3591e5d33be22b88351e6233bc40b8cf12a3220ac41886cf0ed64c9e1a48698833300ecb4d864f0da620d4005849f12de26dc9fe8199057a20c479888171cee33c44c782ff0d8e4dac6708d13108a5b92677c835060e06d466c8ced107e2114678932719dd523e2fe84daa6b31884a608e390336159c266960500a614942f382d12b9d4656327864723294b267c484431edd1bbe32786ee9b0b21246c252679e5a110c7944685897e1a1284cc7ef2dc9224e4cd822683270cec19e833f1d0a3a1c09b94ab008e4d62005d2670016064c39c961c8017499c7bd909924ce3df49338ec709861b4c14a803b093e103c16587f12c464b249c88981026e224c94388f3291e09f42ab800b070201fc0bf81311df956fe489889b0181499e0c990b9889a56fa342c7ef0da6127c20785f30ab22b6ca6289810832596a0c9c03b093e0a540c98647083e24549c28647093e499a0c9c29503261a1484c803b217258f404780d9242942e685c90570daa4272b1ec08f21e94e7e77596291f19385e9cf93f49c2b385c70a835283271a1484c82950326023c7be803b093e4184323963cab4b15243df5061811e3dda0c9c295007626e43428295213242e40c986d50fe200ec09b939083271a14ad28295213242e436a87f1008e00ec96493912c4626140af9061254642c40539459102652040c984eb12ce03440eb943cacb71b4c37555a5a13256940478f7d0d0a00ec24f82952c6a58f620f8915270a1fc437656358c9e191c79955a58d0a00ec24f86e520ea107c48a9385052a499aab7c6ef08d2136aa6fcf8701b23bba82ec0a720b952be77196291ee54d5e36a909d1dc5489e369909ca313502411350a78c9e5b1c93e509d8fe205649c850738daa588a4e3c08f1e551a1614a90990d0a271c0478f7d1e56193c01d86d50fe223fa4e3c685213200ec4e390730c9e5a6c39c90a6938f00ec24f8ed51d7e3b24327927d0c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x51c43e88a5d0fea190c051564783de5a8ca8f82bd0702591c04456239ea2213e78885f581323a920a6c84f1ea217d40a6561b8702564a5c8c0a1070621ec46c959296d70a2c5b545f58976104478a8f7909560ab436b807300e200540218ee32c363dcc24d85f51eea1334b0780831dfa05fc5c8561b826e05ac77e95a185161f7618c80a10706564c16ac8d911b6226445991232b42588a0a6cf51029a1f747548f151ee6055424f942d111e221c46e82a1093e12ec208870d2c361b5c9ac959311e63bf41c0855705a91f760a68f511e2a3aa424f8153054250b444788dd26b21f74ac9414d9ea2213c7718ea9093e3c540a6942d11164a8c9fc8f790e7e3ddab39c1a32cbd213e4278f2a96d70e0cac9484f9ea2193c0208b6b0da6108c70996731c6e0a8c42788feace7108c709813b1d514f1e9e38f54a133128484c53c789425a5477c4fdf89520184a46856d02d63f7a480c9010dd92e462ae93d5278d2dae5b58f1497030d9c1284b7f82ba2dee3fb859696d759cc5bd8f711dc6108c22b849d2ae2043407c803f27f613cca328913170e226c2838ea9029e2dac060816b0632443a5bdd1c92ae20434211918121be115c07c831916f60ca4190836b0ebe1e6419d8b81031a2e441ca8b7eace755c409d8f50aae355c4a8a8f52aae3110c7a853ad87024eb2a98c28f2ae124de30780f909b624dcb11528182b64bbc9409530aae31b54324957109b559c62ac86d52ce959ae1c18ccaacc70644041966188fe04d2b29c55d0942598ab28c147285b00e4a16498393064a22b26c4a5092e4032acac0a12c4550ae24b968e923b4a3c4a6444b88922474225942a9b5f1b5caca944c923b24746d7564b851e0a547fa563d8c9233a2b16ca6d04022a12b11c03d029e0c6405c452781d6149aac9c1ef2bb531c62af8143070607bc36b828b2b264a22492c2931cf11c561498c18870b028409c84b5122a243448992a3132a497caa6889b126231c438a811b0ac6158405c80bb09b619e41c2878b0c262492b0fd61f245a11148f5561f8882113c90441a5899a0692b0ad51f24f20e6c47f4e2380825b02343c0410d0d38867118e2106a5520e0209483289910869518420ac0f0c6410455ff8926126c8144e97827a3fb2684cd09190a1a946854e959d2a3a5c1a950c3828e057c86155cf86325722ab7c5d30a4555b63049614a5cf1d9c973556185720c22a9ec13502f554ae0a981591db14fc625393f0aa331dc4337551180d22d341c1888f110e01e446e925f29cb046c08f800d29bf11bc13f54d780f24bd2884c14702a64422a61c16f2c0d52a6a54813284b7098412d8352a95f247446c54ab883e107431e84eb2ad94f96047808b218d492ea88824306a5036614880d8a40f023c0459168a0c3481c830924aa7bf15242a18d02a7731e34406539f814e05840995391ac5a3e2c2fe8f9288cf119c2348428a6b307bcaea524ba40e3b3a913c56702de530a912c49f0076057cb2587f327bd481e39f905ca16b12242da509d896a42d282ec13b213a41728f6c28d1e19463e0478f14a13b023c7bc505d82763b42741d4090f8e1e3c11349b9861e0c4c110498583465394b054917830239e2446c60b2df91b9e93787c70f2216d22bac0472d7a008c029920682834ec4a2c94d702810b560d195fe823b0c3c08e413b801600ec24f813b0aea3c547bb8647083e245c448829505a915d609d8295001600ec4dc80991e3904ee005803b093e1b9c78a8295213a1b9c4c28e83027627247b0800b1e2a0a5436a85751eea00ec24f840f02a601a444384b916563bf49d88f7282771b9c0058f15052a00ec24f909d02fe1b9c0058f15052a04ec79585751eea261401d849f008e054c034888f110e222c44688dd24be4a8c93f905d290255cc77e84eb1ee6029c0b4819f01a2035c18e81129d071b9c0058f15052a1b542ba89850076127c20782bd05a63a0c84ecee3029a01a444592a32ca65202741c2d51ef63dd4447888711ba586ca35827d1ee61f76b0f8efc827700ec24f927d122a245c46e889100d204ec0aa814d1dfa3dcc7719459070207bca8f4575930a13342ba90210dce26140058f15052a00ec24f817f03463bf409d8069111e221c46e925f1cf115d6373898500163c5414a8e831e56098c2668e011c0a00ec24f82bd059e0b4c1688f7b0fba069404183530aea0c74a578ee30af6159c9138b4d27723bf4a23960a8aeb008c00a803b093e089c31e8575083d1f7615e803b093e068c3ee4e838076127c93e8917112201a409b813b0e3a3bf26f2c2bd28991b9e04c873900163c846f289850dce0a5478984b120e6537c74184cd204141ce3a18f229d07002c01d8f210da6588cb7694de9bcb002c4c2803b052a5a6c31e864f1e1a127c74182cf057a37846f28ce5169a3c6477996a105f25942373c099130a015c92a800b1e424ff415e82950dce3a0e76c80d91e2d1b9e369803b052a002c3738f0d1bc258fc24f804719ca2d3478c8ef323da516427583811d06520282ec1471cf30e0ca8f800d0235261673c89849f3702647914e87811e3b5273cc00b25c52616005871f9d8e022c78a4193811e3afa005c00b03264ff4709871e8327064c38f86858d0a58720c9c74300161c7c0c9849f0daa0b4c15e8f7d087e103c2208f6f1f4e13244b789b700ae) (q (ReplayFast.packedGroup 6 0x125c7528ea124fa4a8c49891ec9b2302647528e231d4135e6220813a982f0a4c2118c1701324b0260bc099092e3aacacc8b6f8e863ada490c0a308461c34754814d1ea2011c935965908b23ddc427c13b0cee3de43e8c2ab2a2a09ce139846d08160892389c28b274d1a1e0bf92f48bff127caff43858abe4f54b0c40a38fa20e1405185ff1e3e3c4422084931e1a3b640f78319051649e432586438e7e3c722ffc0a3070a1f44786828f1e22110471140a3870a1f4432180a30d0e1c4c2ff8f590892213c76f45b7892a16dc4978fac909f12ec2088f5b0dae12ac156807100e600546fa8f550c121254b12892f0b6e24847ab855d2c1e3be22ffc441008217fc7768eeb294e184c3a08ef08bff01042208493109e19dc9e7864b27f2529c0e3800900a2245448689130c26183c2ff81c310fe246444d86b1284602e405d8b49127a53ba427c493109e3e74255807100e600545b78f8d0c12513c9c58f952c1e3c125b7c13702d65684782484f85020ab47ce87158c96573a389c4bb1e6637ac6f38edb1e6a3c9c22487130926136c30987411e711a1e32187d1070a028c34387150c861f441c280a30d0e213c25d8423051e1b9422c81151eb258f424b86e508b204547ac86492a62072c1828d78909f3c9c343c49708823fec42786868147305c051871d8e7e3d6a051cc170e3a1f44220849309762dbc0518c170e7e3e3a60bc38501461f447fd8c1720e5119624b86d3097610449e3828f1b2213342b98464a0e71f441c280a31ff612ec8398f26a0cb125c3049064a0e7125c7aa8609051e41963fb962109b53fee2208ffb0d0f1a1c76d4ffb8882125c25d8b6f0d0e3cba051c7d1130a028a60bc4471ea5261622384411ea5028e32184a9070a1f440518493092e305c4c28ede9beb04dc0b595a11df137c6b0d813281470e140518edb1dbe0a2c711871d8e7e3bb2051c64309520e14051871d130a305e03982ad1eb5261609b816b1df25684793471d8146190c25483850fa226140398281055a3cd40a7871d0fba3c1a38ec71d1f2e17fcb838f84930b028c321838502d6261460b873f1e0d305e09b95a0930b05ac77a94651e59028e321857b070a1f444278f271bea37c40518f52909f12a425d8411182e01cc140884f125e4dac487940d2dca55442ab9160909f0a04711814f09b650ac2f681c7037a3cc442785671309305e25d8c17125e243c93e95bb1e59305e0b581370952136ca1585ed038e06f4149884f807e388c7988ef50ace02841c1811b116a22c49c2889920ca5b921c2c7d10c864a9c4cc849109520e144278ed9182e11047884c179e3e104478c8f1d1e22378c6ef86470e264fd448a890d270a4c32427c3851db2190c1c2899909521f4478c8f110882562483943858c8626642548477092211cc95387d1070a12ec2088edf1dda3b9c22086d30c12136c497892d0b6e2464b688ee91dae213cb078511009210b21c2c643133212a423b849108e64f3495387d1295e39541c2471588923d621c2c3851eb6027c7c74385826e12ec2088715070a182426d892f125a243c9fa95be870b1b4c25d84111eaa3e347048e0d1e0200fc60c87130142305c7fd9625121a071c0de925f070a09d408d47158e2a182426d892f121e4fd423247159eaa3e3401f8714a95f190c4cc84a908ee124423993cd254e1f44a5784411eb605dc232c6d71eaa1fdc1498d912dca068cb05898120420e049438464a95f190c3e892a7133212a4a578f5b1f1e5624af6c7431f4952be32187d1133212a49e684bb0da652bc0bb55bf9eaa5b4477c556d8c2618247c94b6f8c122dbaa57c999095211dc248847305520114149956d2c1e068cb05884f009240841c08511057a09f4a57842caadb0a4c6c8956d007e5bbaab6c2631032089494681ed057a09ec3a188dd2ada57b26c8cf5527363d5a3e8c7d102992e460f78b90829b053479547d18c864a9c3e895711b223b8aab8c4232cb23d426c8cf511ef200fc38a8f768fa31f44771488d8e863df2427c1a3109e582a3e8cf150e8655c43218999095212449538f791ea23dcc7be87ef11191076adf841c8c87190c3e88ea8930b13344c24b6986de2da2427d4470bd51f4632187d108461c344278f151eee19dc7a884592cb204ec7bc82ab1b2211b4a8ac29119d536463a082ab0e1a3df41f7829119b233ac18386970d22006c19e8d90909f190c935884e884310844455357854e4d5a935d51502761cfc7bc484f8c863d42389c6d70cee00fc2208493097610444978935125a243ca0689951232548420f95bb09c21c4caeb942309ee18fc3ea85c324d5027e2498609013e4fd2321c643109e3a7c74d84410926588cb3ac92f121e56ec7555623897647b626d91e58c1e3aaa321c84f0132110409d84931e3e3b6478b89b50c85426639f8f1e9717026478847d1a13205348f287d12c46108c08684570882124c74d8eab0c1e03e4b8389b509e62e2c7578eb7170e187c28351e59d3e1f4604c9623088204ec78f87d11e2d42667958f0d01323a8252ec4952a7124de24b953923ca42623fac4bb08221b5ca0694690e26155c2ae8eaf102a3a7426681a30bd51f462238499007254ac8f68069111224bcb1b86438e823c8a2a9d60f1e35028e151849709761044223860f126e136c004892f125a4dac2a989192dca) (ReplayFast.packedGroup 6 0x17c490c501d8be617f49084e19a45648ec9098607246518ee36d863a9217159c9e5901d1215175694683e30105173e2ea85cf091d382e26496409bc30114a7149918f221f1a214c8b711be10a2470c3d50fd50c564c08005250e547a189c4eb017d0146470808f1b9e238404d80511bd9063e23e928c80a337cc470803b092609ec0288de9051a07bc0c78dd5062a26446ec81470706594415e9359110e581470e8e11099e157ca5c405191c238646f9849304f60c3c83282ab210a014422c805712de0c4c4db8de11c22011c0bf8dd91baa0a4492840518e6a1da470e8339068e0d0c1a28e15087601446fd443b80ae132421d4d2b802a4952470c8e11b91331684c890c91c337cc13d8e071a56025466288e11c31331670387650eea143470c8dd5254e0c3c6f68de9198a382a695c7750eca09ec7038e1911c214349538d2b1be53316156828b063213d46624d2b86220c3c6ea8dcf1bd2382c740831909ea37641c18d2a91c309ec9538311061e23840b88de91baa376418c838302862fd2703c0431c6e05b4839431586220c540c881610259063e01b849904f6063c43f8dd913220e0c15e8ccb2c0a157c708418f806e126413d8e0b25de221c92f818f1bb2381c0c88e11213626dc70e8dfb0822183a0c7ce0b0142063a8b0c0a103de21ec458818ea133497ca6b8120a0e71d943ba830f062a141406b4e078ae60c4418a8e06a0cb0aac131866300353fee12682069f0712ac9554e79807e3752189c06106260c5420995b490ff059443f4e558db2129ca734e07832a04d26f0c311062a598a697c6950e5d09ee6f0809d04f6373c0498de092232314102427b9bda381c6978de11c324a9ca3c84ab055a37a400a804300e649546f98dd5026e244470e849327fa0af436b81ef06220a2c3ee827b1bb2236c44688e124fe38449e88e0a9c0f378404c8dc89a5f1b946f68d2f1bd237d63b9876506260c3c1548045137219a41144d2f9be6193c3b987650dca07ec338828f0daa0c441878df51c16238471b8dd91baa0e0c18c8d2e9beb37cc32780410fee2abc47f4df1a86a547a6c8d279122a23746c84da388824d0c48a88dd051e193c02084970daa07bcb0a4d918736547a4dcc2a9008a26e2677c44120b9305e0f7803d2c0d26e613189b897fb0c643278bfc96f74b846f94aaf9be61134703493f894e50c2490c44d28c9244670e80011bf523860b5887e911b15ccb05487f8ada585a3fac311061e1fd443f8d67071e34ea43fc311061e0e541d38d2c8feb0c441878d331a7e0e6c6c1400d8076127c14880692baa221c00682be8d6303441b780d68c1f0a4467744a58946127c8e5414d829a129405187d084fb09f422684531eb109f67a9844f1f0507b67ab844f1f2905362528497096a0534372870d013207b47528eab081e183c22684db125a09f42568ead0d625b4474e427d9d56113425a84970c1e136c49788d7115e1b4c4888e9d027a0a4c1c1827d265239e2358c1a32cbe1fd44e4876b265907b60a684a501323a94757840f03da3ab4358843f252e3aaa358c4c9092e12d436988e10a221ac20f6ceaf1d4a103c02b8413092e12d436980611d5611348f68d91125e24b402388d728d63a74053945900660e040f682932bb512962528ea88d634cdca5244a5854e054c2528f51007601a444793850d6255747be87431eed213e0ab8b7a8feb132420980610ae6068cb2f9583091d1ac625282a72afd18de9f085b48beb18dc349414d8d6217d40a680991d351f4604c8ea6829b12d40a68099271a59d48f646b18d623aa47a8961d02751ac67718ea9006e4d5c446414d893a5932051c411014600040a68e37008651e478a8f191e3e125c14987f72dca2604a3496d12dd63c6a232c60109b5053600084231e2a3a7c788814d1e3e028c232845900763c7422486770932108c38687d11e1a529c9fc864b122a243443f89190d62508c29a8f168fa3011c3e846b38c023c5a232c0012132000474f8f1508463c440a6d6270275014633b951480030004051804328f238dc25d8411029a119472a80511eb63e3c24981570c121acc26d8281125a01b494981671e0d014672a84bb00a23d547c682931be9119602194791c6e12ec20884651eb63e3c249844102ae1acc140806d02ce3c1c949892d2a7257b2359c04328f21b5c71b8f8f0d663c1c2ae838312562abc46f800d2bb51ace02194790dae38dc7c78b51014e059c7cb93cd2552540c79a847711ba37c2232ce37097610443598441278e119479387b582ce4f32359c051092e38dc14987432ada3e4cac584da829b0004051804328f238dc25d8411029a3dcc7bc93cd2ca6059c77e4001982e000472a95708003305c00086b301323a947588ead092619dc3049625125e24d449689951232508c28887f48d67108c60b845901461c34754814d1ea23ddc023884e80a30a4c83240019242305c72a80010bea395404c8ea11d6201048f294a68003028c60b89210132011c21184590af602bc3868ea51d62124c33b8ffb050209cc83987411d6e184cb12892f126a24b4487899510fe2464aa486b32bae508c6d1800100a21edc3da893f2a4141ce1498eb29ff73ac433b84230e1a37d475982ab04e633aa6facc192aba00049348980982f248439f8c1701323aca6c8cd911bea04ec1528f269beb))) (q (ReplayFast.packedGroup 6 0x4424642829518b132160a9915696172c2ca1b4b3f967e32147de814b1f9132160a1931a967f05648614b0b94860fcc585863d06de0c1459f8c850221326e64d8bbf179a0e7c5dd4c9b8bca22b462c83b5073a3282647cbc10d56308a642c8190d36032411281f5023a1ec43d7843d29512cfe521830510320fcc34d847d16424b5c22e81f5023a1ebc598ccb3194d2c861b78110815b0c943b180ac961718f4521801700520c141124a4381960dbc18795a72bee4b6caec85e9018a1d74642801f005211ec24581b30b6a2c2c1838c8f14860bfc1f98249248d2c2e06585e9190a11ecad380c5091616d41b795f703664b6c3b195d9060e03140658c8f14860784ae08a530d561ab459f8b21161614acadf8b30991f286435589ee990b0dbc96d87610eba569c06280c90bd25764afb869b12fe36b408e83d7190a0a0465d8c8f0d261cd40368291265a35ba647cd73191e35ac1ce8c40991f32d43528c9b04ea323a65acd6d04ea348a659ccb30d3e1ab43548cb8996732cc35186a7196932ce65986af1b8932ee1b7869b04dd32161b7869b04de569c06283d907e60f5c1b792db0ec217a4aec95f70d3632ec34a86931392104c06280c9060a1cd4036863925ae10dc6848d0b190a1abc6744d098d364cb48a2808b20e932ee1828cbb1a1152a622d954e9b5b569c06480c506de57dcaec80c312fe17a46d688fb04820c14a548d73197757fc34e86ab197557fe6888be307423352aedcc490d422f2aaebcc07181a20f46084d739ae60e7c1da8bbf0d5630326b9cd73073a2f343558c4c9ae735cc3508ca0a9530c146848d6fa46a0ed41ce8d6ea8bf52a40965235988a30241cf8bde8483090491a4dad860e104c34d84591b5a517c583405986de0c3c209805925ad48d612392d6a05b024c816503fa43a40fc8fd8cef23b532ee5e48c87076a32ea4bfc3d52bae25fc91a55d7abae4df292cc2a70fee2f92728ce511c4a055c7174e5182be054c7285235abb60f5491a9259252148d623f848508ee48d2af9d2d7090a49647804c3787aa06325d6cbad186e30cc2e28c3e986f17042df8c36975b2ebc5d685bd177157b602a82cf0101576e1b783d5064a575e3af818ca113575c7ddcfbb01364222aebd001233657560479078ab9f015404055bf88661492addc6b90e9156de3fb815d09ea30baadacbdd17ca161c5ed55a1a8a257da96bc0c925ad23ee11d88faab17125cb3754878942521aac1c72705b51b86370848eaae313d4a94556d84264652246c53d091924461bc86cb05fa09c247dc23700650ede0f7838311f20edc176891111f5559636a9590aaa3103c24d9468998700ec661554984720b8293dc061099e49eaa9cc75f0eda4aa4285510d87064432a92cd3b071e360aa39c5d328e515e63b8876b0af11bce36a81ef0de64f6413f48ff88a223fa56dc04115b54d9e3af9366a8ab1dc43b0850490371f5c40d5145a8aa4514325915aa8ab191c3249140a6cf1dac33852d9acae3d6231cc2410c7207e2969c6ad248b08047995235a5220634053857728a942de1a4833b04d1255e21489568def1ffc37b8807216d48ae214892a8d070a3c99a463b8d0618ea89cc2d72271478611782ed04ad46561b68482a03b49148ca91e09a4f08e49b34d07861e0db41a94cff8fe21fcc91a4cfb87620e7c6934c638b7248ac80e4c5ba5b24b4a62ccc5919f6316c2e28d0698b333fc62c85bd18c533fe2df85c119fd34c61c883ab074634c2a8ac49b2a494d5e41f93568843127c21052e1894e4b82490c493124100060d88000a503128c9405065889a419225cc41109711d6e24d875aa8e3125ca3854e3892e5b929c5c49b27154eae04d93aaa5ab026c96a4fad892a3eb2a6bc1d12d89406e031901a9c1758fc705540d8822503294dc49b253526f626189bca8db1884a36547b850656da825c377209537d6053947a98034a9c6fa478b8f163002252c499094952be22695baa94f0054a46545b899a590a94cc49b253103be077945a9c9709ec7254e8980a23a2238cc4bf0e312a8e24a8aa2a8ab018ca2a45cb897e172aa3fc48928fd1f863f0848ea94b0604a4fc60509de126c2ae92052a525b4c4a6543b830250ea9bdc4950c024deaa36c5672a015196042950727cd17ee20885faa86b05b49e653af82da4eba103c24d0936081a8afc72322bd50ae37d946ca84b1d7c4175389861e0db49c4542382be50b28d6c29b23594f8639383e510592e7e1538b9ea7ab175416d429f853e3d6a9e8d3d1202213c47e153d189e613bc7e453cf85fa425a9e5c3d707c607a29e3c3e305c14d9e1f195f2a6af20dc41e8d82a1ff48dc8ec84f521fd0bee17d837301ed4ca6805804f1f5d108601d8420973b4ca45ce4421884201a214fc2a5053e45da9a1cf5b20020a647fa532da6523d6c3248ff4a653191c3258ffc92930bf44a4530d89364f42394c729048a17d225ed4b309794b864029424a4d713fc41652698ae6018c2099366a4671b4c2509686a4270654a9d51ed8946592227fc4a709fd23e61c1812111f20eda8f2c283293d426606e85512b025592825c8730d7e1f1243ac8750f8d30061ad80b506352fde3d386332db12fd614d82a122ed2f4e0ac904a875f2f4c1d78c0117ea0e445fb4c0187460e5c600506589265a4a074c0e701d2020a80ed01d246e) (q (ReplayFast.packedGroup 6 0x2fc266bc30f00b2097c55e8b21286e0fcc66780c910ea0c1465f8be2999f098c747825a997f29f408e82911c5932e63609238957b043c0ed80c502ee05d4ad383fb89522662087c97f06de043c06283fb1505043e1b78abd021d329e64292072059321683592071fd92af61b783250f3a1d74ad3897f061e0fcc0ea81db04b60c14653425f84be27de22e8016877b04dc5b48b3e84bf0c141de8137002e25fc065836f04be1cfc3608743157a32746538a8d1972032406189f703c20fcc2d884570f32120c4058a6325cd27de09b8305193a25fc12f80170d821d0c55e8ca7151a1cfc17f843f0196555c1ed840b0b623f343cc880b20421db42b585e704ce32144fb829318b23f5c09e8fea997b054c0a3910099730dbc65e4ca7950604b4a0395a6993b4f3403680c92b4d2a364f98ead1513052c74e49f382be27ca53ec1f5044928ae515815f028e3912515c351069a38bc0a58e20943b0ffc08949fd88ea12142d749f7a212329a12fc305026e25fc065836f061e098c8ca95a725b632ec064875d0b6201b46b5825e93e7051c7804875a79a4aa4ad343bd860a04dc4bf8a1d06de032c00b848b08f6018c02f8cbb026e16bc26b83ff101e06a639f845c802f06a4515897f002e27f418282ff13e609d44fb4017835228ac245847b12fe032c18282ff002e07841ff85af10ea29f456b4017860a06a4515806300be005c02c897f01960dbc64e810b143a0ef4241487580be570443a8a8902963e4c30690289513018c02f8fd10c023f5243ac063028e057c77e860d22791cae11785cc8d1308bc5c083670efe557a0d4c36f0352044a1dec30705fe0c143a1873f0e722af454193cd077a1a2438fd2e30e3d1a269e683bd05ca4ff404080232a3621d43958f79054e1a2243ac09925d2107e0518f12877b0c5c9fe83bd083e4ba40a68eb2883f0c5c7bc814d20610ef67f880a31fc90c5e74c8ea901263a7a0d4c36f03520c944bf830505fe4b6c9be93cd060e016406581e107e607541ff8a8328120c5c1de8cb91d620b9420f82910d132f6c5ec8be30efe343a20fc14702be44ea1ded2db1b0e07d470a431787fe50241f992db060e0c1418b8d870d9e07d43d7811c862f1cfc1ff83050c7a0c5c1de9049207621d47ee43bd9f4a002c7af43178e721cfc1f982ff060a0fa418b8689077a3d6c8eb8cd70076418420f95cf2546047474a89311d2258dc74543bd8fe20a9c00586ed130e448c1de81471df11a26344902f204e21d47e846898d12475c81c8fdb0c1a0e0c6a346899d5621d474e41a98eba1de43cc87930f3a32fc59080c9060a031403680cb063e030c3af8763060e0bfc02c897f06de0c3c5448d6b023a06a426b8ccf03c207541ff87390d9e1a2441682412aaa17944568c6318b20e7456c41a9950604cc0ea8a8d0351333e3bc87990f261e7465f8b21063e01644bf80c50196032418282ff060e01b46678a8985ca2a246918d0f1a421cfc1489012997f0dbc65f80cb0f320dbc0628d029a4b11e485a4d23a46a10646854d21ac963d6a687cbdb17c62f445dd85452645342e5ed8c05073e30ba681ccbb0b6104162e281049a032e748094cd384fa1a148e74ccf9f1a052c7824cbfa49e32f65b481e1021d21d61c18293199e33342a2853f19aa21d46684c9d993a3a5c7ec4c9d828e054c8834c87a23e051c8094c218fe61fc48ee4bd5983630942c38c1c95cb0e0c5724b0fa60e2e02572c29117a9016634d95e100b12a3623f8e7c95133094601839f17b106a61ec81a880b31a6c22e805894df48dc81d82912b69294e91e9237207644dc0a59258943b29bc5468ae5073a28721fac3ff286d01661fa879d26fa25fc17f830515120c1c02c8c869487308435186af179101666488a4301961a6c20583f50c6a1ebc1b7879d064a4df410f8211060a2a24183897f02260ffc52980591a4609ca529c69b08f6122cae085af14a64bf43578a6f161d32461f99536990f32f435186af1922321c13a8c9c997b32f465f839d18432f043528c20997f35243528c94997b320c3528cea98bb16d431844e989d21fac3bb4b0b8df619a2205c1e1286d0fd64bf8a4305fe0c1454483071616032c1878819164203240628225279a07d465a8cbf07ea078443b95372aad0fd61828d01107a102c6048d5119a60fd42a080672075102e41e869b0fae31745e38bef18560d9c352877f0a821ef462089a508164d8c386950e98bb0c141fa8abd01022a0c1ce8cbd18ba046403c906287eb0ffc1fa886d0b623942680cd011ac209d46904cbf9a4a35c413a8d0e996b1eb41ed811c972b10dc02e8b950d2d2a2617f8a8898bf0f5c3d7824502392a265858a430d3625fc065836f19664f341828cb50f3a2a2466a8c0d00ce30346aa8cbb197235942c483b5052635d437d904095130dbc4bf8a43161632cc1828cb50f3a0c9406193cd0d36032c6858a8917c633dc65f8a8b28a232ec65c8d030b1235ac6b6805518be07540d4d45f0351317e5f18a8318be046403c905e9adb1e741928be31ad604749738e512bfe0ffc97f4d6b87b20fcc54184d69a471cd43344d0b996609d41ce8bf09a13308c5e586a7189132e665c85b0997707840894cb990da4bfc37d95d2996b35b469182751a150b7e0ed82de96170c1c5854cb3818a493a653cfdb027a3fba642c5e520ba) (ReplayFast.packedGroup 6 0x311c6158c43187217045f18a6e822726ec20582df176e093c18f84ad07b232d44bf80cb179e044caeb826b1a120fd461d4bcf8efa1e1c6164bbb8f7229bc4d28c0f26c657ba572cbcf0b822e8a089c9bb0816044a135cc51185e335c61e8a6f1899044e256836f02260fdc7c484ad06de044c1fb82df176e093c06585b1063e0f6423d8cb5002e25fc5068ae517aa09ac6264ae585be2edc12780cb0b620c7c25683d908f632d400b897f06de044c1fb8bd50a8209ac61e4a7d8b72149c5d649bb86de12b41a6830f0f2632fc3e3468f85be2edc127831f08f6005c4bf89bb0a3a032c6858be90b621a3c53e8587200e2b9488a4a7d981e09d45f249bb92fe11ec18f82df176e093c5f482e9137529be2a0883d17b526ee53780cb12fe0c7c16f8bb7049e005c65a847b1a161e1c25683d9077e2e9453e820d137614745ee49bb97ca2f9c41b85c10a8226ea53ec36f17a20bb45dd86c904e129be16f8bb7049e0c7c2568cb512fe032c1b792351a161e74192943703c20fdca1e868f281208342a08d0f14fa29ba5f4cbe917e60e7c5e84be38efe1e1462649bb97ca2f9c5f195ef13761ee2127c1db049d2ede6598bb7095238dc6484c1b86ce53b25dbc36f176e53ac241943310da203a5dbc31f095a0f641a6847b196a005c4bf80cb06de333c20381e103b62edca048a0d17aa09ac6268541187909aea048c1b187e2fb461d8545106e30747a6839f05da2f741358bc4983715042c38bb5189e32e441c85c1216658149204bd5a81230a45f58c2f186230b441c854b1e9a306c68582ed178609ae10986cb04d52ede20381db03c206c4065836f176e30145d58c2917d630bc61888390b82233c7a689c31a160bb44b28bc30c2e186c109826b0d9613645ea4bb7880e076c0f08bb72812347c6268c5117e630f466b883d00f248ecb0290ac9a3f50246878c3f17da30ec03c8837215a43fcad195230e95343e2c392371a13210c41c8c4e976f2ee45db8baf1072161c91b4d038706416a66bcc3d176e17046284ccf86de0c3c256834d197f4e5c0894cbb993a2da2521ca431a1132e65da807917e1327664e86ad2821327662186af178d3246ad38a89808a01ba16fc4ad07b225fc1b78a8908ee0b7c0984c6398c63244048809522d13246851809d20d52a261b782df1511323e82b84f52161318e8a79083012646ca62cc69b0d2a2cc228ec1e10a392f6e3dc89bb2bc92da66478c1e969b30ec61c86ab17892a2623d897f095a0f64098847f025a00840448019002e17e60378dba863f0dbc65d85f883ef0c7c06180c9061e4b5c0fb8485090e56f427445f98bf250da43acb4d1d5901d609b8b692b4e544c4fb80ad167e01d4107803308fa12142f345f9895a0f6423d801712fe0fdc43a813716d2569c2fc804500de11cc23b90210262251e5448bdb128e316404a90f098b3251c0a18095224d2f6e86b814322292a265448947012a05740a590ba951305740a590be8bf304dc5b480cb077a04b40989513004211fca0285f902be2a245ed815d1f512f6e0ae8fc31f8e3f2c277860317b517e65a68fc9207a40d4803904320223ed427985f917b70b0c68f4b4d969a02340ac90d6969b056482a4a8982ba3f0243ac4ad026e0f6423d801712fe0dbc5418875143a2a2455ecf01028e3ab2544d2ad08e640847a18a539d9602547b94a1d943a4ab4239902102963bdc515cefd012a3aea50ec15f1511281e2a08843246d27de23984770bcd21d609b80cb1f9a408471b8dba895b0dbc00b8401023a1d74192897f03aa076c54181e1080632d406584ad0eba0c946ee95b3028e052c43a8e0f0f6238dc2d888051c6638a415b829d18b121d67188e371d2512b6ad987ab0f6221d223dccb5002e25fc065836f07ae03dc200811d03c207540ed87b10eba1eacad9832515060b6423d84ad10eb2eb47468a1d1c8d12b65159523005a39c40a58e4088f721b42d841f585b2512c16d41a985222d3202cc3d70486047200bc017157a016420581f501960dbc1828307193a11740d486c10b62206424141f59642005c205805908ea11ec55e80cb06de4b5c25692db279a07d40d485b1094e21b440592e707e6044a256cabd095a0c1464e44ad957a102c06587990b62016400b81a9835212b2056c36f018602b212fcc631c31016602c89f6821f286450395c080b32af402c85e901960dbc4bf825f060a1d0c65d85b10e721cfc96d875f2bb221d4087811307e620b43478a53041b30341068c4c94a7294c4218a7d907a3142529cd0b0a82294a347cc07187a0e7c5ee43f5906e30fa02dc05b098e1a3a02cc0cb12fe097c55e805907ea50242058a0d060a0bfc53e8bdd04ea2fb253ec2ff060a29f42a08bdb04ea2faa53ecd0317c528761c18a0d980a30342a08c06940f281c2a08a0c841b0e7c5f14059943a07ec55e887504be005c02c82e501960dbc106949504320bfc65f86c1052240da106d5c11642032455e8875021e097c00b805912fe0dbc1878305197208346488a7c997f2eec5ed868917a129f653e811d197e4574721420d84c60834b6a92d69973206408983f3199d2876590831f06de32e450e87c69973570459080c3157a097c00b805912fe0dbc50d943703c20fcc0ea8c3b176a335ca4a95a117c6343c65a811d189e56cc2e08cb89a1f30341218d0384ea)))) (q (q (ReplayFast.packedGroup 6 0x4b6aec825d2bc1044e02e836f002e044a03ac36f002e017403a8113869202b6436840280eb0dbc00b805d0692100c439836f002e01741a4840103b6078406585b1015a100c41a81d5036225fc089812d00ea359c6ba8c6d194216242a08c1b1e8626944d792c712ca28e430b861d0b7217040fb4075815a0dbc00b805d0692100c41a840103aa07840d8897f0b1a04c46b28ae315c231ac64f8f4305e20bb466a8d1910c2090c11f8d7725ae0844ad383250a56086c3b18d5d00ea099a098c0ad0b1a0dbc00b805d0692100c41a840103aa07840d8897f0262326462985410422218465142118f9e17041e98960826316341b7801700ba0d242018835080207540f081b1045a25fc098821115b22b5c7a182f105da334468b949510c2317c121823f1ac235a46b192d70d5628441e995a7064a269410d876312ea4d8c03a957b2bde108c2e285291ab508464bf801706de01741a48403080206c40f081d50b1a04c441a8541183626944d792c712ca28e430e86170b7217048dc836f002e01741a48403080207544bf81f7812a21846af8527136e42aa098c83518d2150460d89af12ca187430b85b910c231bc2de8c670a4e46e44db8095215504b605683a1061a044c1b7801700ba0d242018835080207540f0822d025a370c6588b4518f22d0c3d1877f06ce0f2c59082411b821a944f089a5135a25d447688d101c636f409892db03f60952098c7630f3a14946df84232af504b6056839d015a044c2c4836f002e01741a48403106a10040ea81b1025a318463e8c55292a15043bf8c1b18f6269c3559325042216e44308c7f0b7a31dc13384dd0ec613f40578324825b02b4089811912fe005c1b7805d069210040ea81db03c2032c2d88589025a2a0c780412d92fe005c1b7805d069210040ea81db03c2032c2d885892b4e04b41de92a7223a00b44a3412d8b1204b40988019004211fc23b808300de21d2089c0ad06de005c02e8349080620d420081d503c225fc06581131b6636dc6ab8c75195e0e7467c94951b6a28444d29363119e21846dc411386de005c02e83490802078406580ad12fe044c1d08d4e822702b44bf80cb02260e846aa4113815a0dbc00b805d0692100c200897f0196044c0fb86ab0d4a0e84065836f15a62b446a88d530f3a090419241f78ef620d40ea89e1134a4d8c1d08c6510c235640c2c5c107a657ba089c3a1192d02b61b7801700ba0d2420188350802076c0ea81e112fe032c056811303ee06146028bab185230b45e1877b13c226949b188cf10c230c20c2c36f002e01741a4840103b607840fb8113015a100c0ea822d06a225fc4308184842315043dc820d92c6185a0c2c7ed17c620d40658185174e30446038a0d181a0f4c5dd41858fda2f8c0d887d3030a2ebc61d8c3f178a0f2c1b389e1134a26b49b188d1103a53e43868a7d136e0b748f08bec830b1f4c18687ed17c6032c2d8836f0b0e06145da8c4f17961e942e088cf137e27044e1896d117a25044b287f91472185c30c820d186a14fca4a8c2307ea08444fb821f0a4a13743b184e5039a0c942f3864125521334844421f884610ccabe8c48842346ec2938095136e42ba0c2c5870fa61fb45f180cb0b620c3c3d185410f7226944d389af136225b44b287f90c2e18741cf86e50b722eb457284d906ce08445dc958104ce06143b1877109ce42548994211975a16e49b187d3061a1fb4065836f079a1704a7c8ba517521c34a4a95bb04ce0fd45d984dd0c6622120fbc113015a0dbc00b805d069210040ed81d503c2100c4bf80cb10da303c6178be310c209aa089c36f002e01741a48873080502b634d95e102260dbc00b805d069210040ed81d503c2100c06580ad18be573c4368b4d0b6210d42188bbd179a2e8c5e185870a8201e485541138d360dbc00b805d0692100c20081db03c20d444bf80cb0f3a57dc108821f064a030caf0810f14c6218443681f7048e116c521405d82261a6caf08113002e1a3c02e42df942606cc019424f94062814019405d8816044c34d82df176e093c18f84ad07b20d3423d801701960c3c28e85b100ba32745a68b69015a2e54040843508622ef45e68ba31786210c2c38079037a42cc9cb906888631aac6228bef176230ac2c38079086110d66168c4d17e232e45e5858708630bb483f40ad815a576c62140ad815a2f1c34e8bc8815b1a943558c4080bb0b7c5db824f0816032c00b851d0b62044c34d80ad063e12b41ec834d08f632d44bf836f292a26ec21b84e90e3610c4810805d086a083464d86a51816312c1cf8be0886310c422c471b86de1e7419295f70422032c0fb44e9943228544f7448b88fa56c221bc79d061e479c31a93ed082610dc219871b2b42122c27449bb802e044c34d82df176e093c18f84ad07b211ec52191e7139236ea347c69b255d102e00b81130d360b7c5db824f063e21b420586fb0e9d102e34d836f04e2327422e8b688227044c436836f002e044c3cc8bd10d1e0b7c5db824f063e12b41ec847b196a25fc0658407081626ec61d4bd190d21f1a5e7ce9f27564b548a449bb819630a46038dbb2c0a272453e8527186614bc1c191348d1f07844378406881736ecb0290211f9a097a089c2df176e093c18f84ad07b232d44bf80cb06de1a3ca4a840b1376044c1fa4bbb8b822eea1facc091762) (q (ReplayFast.packedGroup 6 0x374ac04ba7a9fe4c4c0804ba58a9e1efa5bdc36b0805041e083801696d31b0422a499f878608bc1af94428cb7010436a828f18ad195e32b87510cb504c6098812d825a267c7fe497f80f241d24b0c369213125665bd8b6888a7114c77e484b84722582306c97f1a49114e22980991de5114e229815f1e01114e0ac8ed7026e2e9c04d8ef7174a026c77b84530e823c2a229cf0501363bdc77f8453093218342758ef90076548439a92a32c223c22306cf0501363bdc77f860d08a6129c24c92271e06554c4978935121e25644258ef900765ad4a5582ab1de9212e7828eff0f6e1fb442588170e6a3c225d3cba70e7e2e945d3c09b1ded2e965d28f06906720cc43c4ba580163be25d1c76d0ebe1fa49de4b99a1fa05248604b95867e0cec0d64b7b96f6337c41b8cdc96f720fc41d8d1096d3345467088451a252d3622986012c492d0e1b58373044d2c8623a801d00e12b96469825495c31e5c28247fb8ff6200482c466b855e5764a23866b15f12b5e1ea92828afb0a0c2be489b8142157427a93f5121a244c92f889b24fe54d2568c4ab292d2abe3ed93b494fb0d2419d82708bbb1774a5a4a63846a1c444c64a438efa485a51cc0c52b4d287611782eb04a128666ff81910042020250ac559097e5312506c44f18ad204ea4680191026550409985b507be54e40c649ef85f24a324f6c573025d270e0978b3e937f087c75149bb85ca456c4dd802d20d926ee04a916a93730dcc21a497f891250e4a0f496d8baa06aa328c601092a47fc26d457d858a36ba2b2c24d089e5172270c441092612d4020840f058a51ec36b8daf23ca520c46c88dd11ae19e432892a3126a263ca9084db0e2e13842be85bb0faa1592414c6d5052620a24b4c49b2ae124f622e955a914714c4070862f0c4e06c42bd88a28b47168c95841058efe14bc082893d0f791f161bb87c492c71dfc26f81cc92c30f8cb55494186e21e4c6c395d8926f1e449f448fb838e13644b448e783920f1c4208101103a4d8c45048758a761fe607081028feb17141e981052bde25144e147b98f265772093c12726e51c3e3be85510f7d11a63c4820111ce0952231c2852a0910ae289846f08c611a422385f70f7225742e3870f2aa652cc21547b9888e118c49995528ee709ec6f943478b3e141213dc27b068d1da636b84bb12551d5e36984c312551c7e149868e84f738046f6827b001637246f68c011bd20a4c557868f83de193c36a849d24fa364456d45b183b2020a137c5b11d120a4c13745b18dca0d1a27ec05709925b82137c26f068d13e60288e7486231334310819b277509be27e84f904de1d0c2d8868f0e3e1d5c6f980a30622110470043119c02002c372876f0eca0c447118e5d1c4e24dc7408e071cb6202c71f8e3b02e21fc41c18143181d1d5e73a8e651cb22dec711471f89f216c4137874327fa0bfc17c86e50ede1d94188830f1016332227ec4f904de26e434785b10e3e37cc0058dc884df1b9413785b109f21ee417c93fd0ed21a3c3b9876f0eca0d0c3348e0116f6116413d87572c0a0aa441984fd1b42366c3888d1a8f731b9427c826f0ede1d94188830f0e8a38043ab827b276e0ffc4088cc88eaf42146f9813b1b911c7e0a68e4a8e371a8492245b19c021a3c27c87730eca09ec02885b11c0e300421b871b0e8642146f98e791c463064799471b84f630047038df300a21c6c3278de88e37014437287650ede202c1878de91c3e37543f883191a791a3e1378e1c8cd720dc57e4619a732165a2efc55f23c9149e381883715f513e67008ded09f202546e744f99c02014437284f889fb58d45cc8e7289d31a8c5a7426f84de1cec39984fc868f0144700426f9c02149c3b9876f068a0d0c19c834704f6014424b86e50e9e09bc2d894b1099e495484d82d3105e015c0c886950e5e1b4470f8e151c2237ecb158dd90bfa104422484e88b63373c0478dc884df149c02886e50e9e125c19c87650f8a1dcc3b7834506860d1c600826f0cd6202c2d88dcf1c3e38546f484b70fe219246868cb71b8e0c143578d852a6116c602886e50eca1dbc3a7827b10161dcc1a283432962133c92a909b05a620bc00a805727521a54397847900e201bc18281d327221fd2293c7390e6213f66f68e01012a373c27cc02d1be513a62af94b689cf37b4700809b1b9113762ef83e701e620bc3b6852883ef0f3c06e88ec822307dc08844ad895a3efc9f2904c895b12b47d480931f8912b69f2809920a511ee3f59058886f4f5c338443587ae0bfc204443386ce151435787be88631abc984440b87b620ba18bc71f062d0fd6266805c877b3f3c80881451f850c7e0168dba84d7026c75b41f783ee392404d8e4c848f4b64b2b9008848702748064241884e466211fc9a70f7d08eea8b89630c3908de4d689a712e24c9432c875709f1087e96a93ab1e7d08467a1809b1ee507de04b80991cc504c61448c5a825b0a1c62d4113810636ea088ce251c520274715410f86a239f2064cfc921e2026c86b40c39f8e3f4c81a407588ea121c385405d80aa020a00bc36f12fe005c02e8349080207840ea81db00ea044c08880cb0b6208e411b823b06de02bc06480c3150604b40878a1d02624b34019413188ea4aa40158ead028e57ca087c10f11f656f450489ed143e283c50d8a0b17c6161c2a080e32209) (ReplayFast.packedGroup 6 0x539250bc48508fa56f42f5468f942e109c50543b78d1e0edc61f8f7c98831e6411349ef804a11f44f74c3f9f363ada347c68f1ef930f600e9479080d30ee3cf832898730e6c5654c278b42031c283468f803a309c7a69479184e3d3423a801d082601c44cc82811ebe3ce4964868f1f4930de61b8391072a2a3a61bca73073e2bea61acc3114e60e5c5594c3187220e3c5364c2f93ae0e444e84c27813a0edc7914bb9812a3af21dbcf5f17723d3423a801d08263df461783b718623604038899928f2203c1408c2708b204545888b070fee4074325919698633adc1db8f7d185e30c47d08413082e1a4422c8b091ede19dc7d34c319efa2ee47a6802524aa3a1a613d2430d1e464a1dbcf7d185e11d461392ab076d309e34d8bb91e9a3df46178c2720c23ada616c79f0a15309e34d8f7d185e2ee47a681b108ea105c018801d004a11f420994c10baa4a3492a8831057a0b3c34c8c2705f20bf417f8071185a08943608b1514a22c245758233078e4bc2616cfa500165a947ff4c2797721cfc7a64bb9836211d400e8413185a309c81991d523de3604955806f244643ec5dc91311862306a613cf5f08ea309c13592ab1de1309e6168eb7015e30bc23a83b7803a36040378163184d04861c181ef076e0bd417782050242230a619c5b90a5130c62219218985f104c61791c7088e4762617c441089a47da616c09b1ef930ae1c78ae69853502406a4c279de23c2c7c98c1b8286306a60ecb19182a2c8a60dc49b007e226a60ac4150826153c29a89db2aaa2c5a608c7950cd1088e24f8222981f14bc2a489dc981b280456583a115f51b8626680610ae21b822bcc4cf2a0e0214810960503221f8c2bc8d2e897b12f4aa9493f80c615b449f4c0b8aba05149bd4c09832a544a603c5ad019a16ca602c52324d21492600c4b3291d17ce87d85f321e52fce7c88ecb24aa3d0a5f8c1592692438a5f7c49b2df923a6474815302ae053c7e44bed811e3b2a434c8690f892fa68778f7297cf18046c44be38ade42825f0c27d0d0a3d425eed1a317b70b0c848459b8b4e166caa04bd586c24bb41f84bd1abb203525e5c66f055619a25e4c40f092624aa5dcd16f02c640ca5d2c70310ca203a5c9c4bb24b9212e1bc884a90a71f643c6885310152c4e4368a0786d6248e17f80f691d358ec7df815d1fd122e63ef88108eab4af42a1854f19ed1d4e555884515511c1e42a920e8ce71d4c491446981ce0f9c2ec81ab25e6516431640eb81d6039c2f540fd86b61e2410086ad063611a44748335110203f2284c3d907ae4082199c77f2b490cb61b2877d0d562e9210dc1bd00f2419a107cf33055648b20e4c53101c20cb20dfc0f32add06de3c98d390f1a36a40db83a71afd06de3c98d390f1a36a43af839b186e3532062c0cb1afe369c0628da9036e309c1c983a51a9a34e43ef879910d64c020dbcda71afe032c0628da90313169c435931882171c1c60a4101838a03fa072c835263103161b18845075a0e9c1ca8c271a7235340628b9301ca32b41b6958f0426033496d8d8d0ebe23ac65489af18e6220408040e586c603946d0879d043a0ca40668d8d11d626bc4d888811212042c68e875518e6040606e81b7020103961b18a11134a26c445c890901ca0cf419d810b1a3a1d546399291078a03740db811707e20624172807705b1042e1e182eb07e206dc0938c7281cb28444d88909135e22044d688d10d560d8c0728d1d07860bac50e83f103f606dc96d8c730ebe32a2072c3630eaa0f74639818d01ba06dc3af8672818b2c5458981dd06de031451c821b041e039408540cb9b4e35fc1b181bf1a72032c4d688d103920dbc1998cf1292a36842848da9075a0e546138d4d018a4df4ac78a390ebe32b40fd86ab143a518468e450986de52546d0836329d655b42418c27195a07ec1c986ab17710cce0e481bf1a7235fc1d583a91b5253ac61341c98a1232b46cc8d7f172607246d3854f037e34e406589b1121226bc440884906c60bd41994755a7fe049c6d483ad184d0cce1f88333020514266cc8d7f172607246d381bf1a72032c4d7888106da14241098cf106c60eac1d48bc91b52309c639879901ba19ce08083248a1306fc69c836d1b3235fc5c981c91b4e153c424832125b6120c3cf8da910f236342c38a07287a45ca065cd7f1b3221241b194ed1b1a032c5c9854f03921ef43bd877d1b5236842848cad06da0864241450986c61ef43be8da10ef636a43e0869b0eaa1e7c18787a30d4a36943d7915f0c6a3474a158673043a03846788d9309c609d45e58776819735fc1b18d99109253b40658d8c837f369c6bf8d9910920d8c1d283a7071e309c6d48d4d27fe551c68e8c73037e14244d88909178929662d48a588a134dbca768b491726363429a80c70b521e5c2844bc987562f246d44101815e033408085491b192f3625a958a97971f7c6a64bc987220ea46a69547184d2f1e29a8b48978b0bbc1e183f086030dcc18084029787076c9f14bbd86e60c0420045098a12138c6c94bbb86560cc41f8931714212ee650e8d4d27fe34725dbc78f20952ed611986a704a92e663d48337128a1462061c0c302b22e625d9d44901112ec605b80b313a52ebe4f889fb0402284a5d6d33b02b23f8c09c8fce83ef1e9c0fb420d841a1ef20fbc23503ed2eaeb6e867c9753))) (q (ReplayFast.packedGroup 6 0x327c4238a5b0e6241dc6844d0b876e312c64d81f712ce293c68580310e061bec52389410746292a685ca49149e009423e8c5714ca212441f8a5b14d2215c3988d0981122f7267cc7ab090e11d420b802b08fa1f7c4a993b88a4f2be42938afc99c3211441f870316c5337e1f3920e99bb0edc57d8af9106e210c57e907715e1259e0fb8c9b18960edc4b387310d92313c0c78bdc99a3009423e8a97251a2f765ee82cb058a41e265bc485005e05ac0974967989632dc66890b712cd334665b81f719a1335e381807099a346543818cd099ab01e483c4cd199a230d456583a31561334661a8a70996f312c23a801d196e0abc0384ccfa0f2468c88882cb07062a5265fc3ed07de451a65bc18f1b7507de64d8c4b090e121423a841503ee0dcc65b840301ee0d341a183db07aa063c3f59339216e2d546dd4cb98d8601d265bc1f706e6312c2018c4b004a11f41eb83d901121c0c5fac475003a25260388dba83ef326c62584170062007420981f717ea1cc438186fb148e297c11285e91496080c8bb840306921a644a44bf583ee312c1b58475003a1c0c523960317e907de64d82e718960edc20b841314ce1cc465b8a65106e210c5348a5b07b620b441890770fca17445118a4d14ae0c349b6833d06aa0dd41b58699139e292c530853d29fe26940fb82db149132de64d8c4b0e621adc1bb8a61080603dc42e8949149229a438891a29967210c5784ca1908a211c5a04c9b85ce3d620c7c025031d31e61238aea97b72aac5568837155126e61f2909692932984012847d07ae0f6c1ec8a4914d2122c044871117b50b9e625869b1372326c63c87030df6252420b8031003a104c5ac8b4f15161a4411e872314ca089455481ff05ce45da4a4cc790df61c0c13789b90d36312c2438475082e00c400e802b08fa104c65086ab12921eb43ec895325f608a46598cb58e421a42659c475003a2fd454349498df61c0c1db8caf107e32b46598a611292122c3a6494986e600c400e8b1304522522659c41708261a54658c33d253d32be20b841316ba08f45344cad882e104c57b823d149d328637d83b7082e104c5a586910d2a1c8419e834916ae100c41f8af498f3326c4dc869b076e105c2098ca1195a1a443908caf18f21ab43578b4e995f104c34d8417189626e464d8ca1195a1a4439186ff195e2aa454582e72332466c22496d5161932be209869b082e26e464d8ca1195a1a4439083b70d5e31e2656c41316b21aac3578b4b16d22c22650cc9b13721a6c1db8ca116b231545ad8a61106e45b45ae4ca1882e104c65086909947105c2098b4b047a297a650c417082608f43908a6514ce20dc5344c9b8d36105c2098c9b0d2a0cf43e54c9f94ce20ec5344c9d87da0e9c8bb8b530402299a64dc69b133626e45608c9b0e061e34543886907462bda64dc69b13720edc5ad8c9b16ba20ec4788af6993726e45ad869b1896326c42e8af69937266c1d38ac0993317442904c978f5a32463ec905898ef2be434e8af4937326e434d841318ee11542744c7f874e2ad2635c2fb22da122a34fcb530d3e2c42274cc6b09d22c1a635c69f18d531de0da8c7698fb2bfc34f8b1c98ef26e434d841318ee1a8463a4c778d36297c34f96d514a126e634d8c4b076e11d400e802508fa1bfc37d89b918ca01c463b8a6714ca20dc534874d211231ee393928c98ef1a6c209845518bd31ce05a90ce98bf1a943538b0c937331dc62f920d0df61bfc625802508fa4a9c63987271e760edc012847d18f62d7c5458b611f760bcc41c808315f22d040ec89b898f71a6c1db84130d4631e622c8c6898ef312c62f920d0df61bfc33a83b7090e11d400e847d18ee1cbc17d895917eb01c45fa9001052e3fd263bc475003a009423e872700e231ce946908898d32c3458888371629317e34d8c4b0e99313e3a98a9698971cfc62586fb189e312c37d86ff0e7e1cd41db8c6518be30dc6348c7314e621145474c73882e105463b8ae715f60e8c41f8ac518e62d8a63bc417082a0ec41d5883715662b2c57e8c738f3a4b72634cc691515315e62b8a6698d32d7c1d58af898bf1bfc20984170d220074012847d05fe51e49468c5118c20a4462d8c5e98cb105c018801d2a361e3c3374c4b88261cfc20b87350d2231946258b4b18d2104c1818a610d5a31b622a8b0898d3007439f8413082e1cd43488c65189651e45a5802508fa01d45438c6905fa4bac9468b590d520a4462f4c69950e2d2c018801d14c208940ff82911fe9319600e947918a3404c8e78413052231444f78459048e29da625c7350e7e121c23a8c6918961c2c18189ef18e631943538a5e98971cfc634870318da312a63ac6a708aa2c1a639c4130d3e1a84637c45514a131b6018801d0826089422c824725d62c1c635c69d161931a600e9478989731a45428291189531a6209869f0d3a1a8422c8b0d21522942633c031003a266c906822098cb104c62f8c650cee4704047908698cb474c047909098ab31545ad4c5f8826402c80b8c5f1f5d31865458a870d4a291a62fd3290dae0b2c33b8b9298b7104c1234c57949e21145324c5596b2211457b4c51811e4232627c3b7082648341838459048e31365758b0d108a2c42625c28b1fe93126242802f039e54f2623cf4f1ea6111c7a84c45957621045634925915e235c4924c438706) (q (ReplayFast.packedGroup 6 0x1d617382af0e62096462583b700ea0dac20180f707b6063c5ee8bda80eb0964173826f0fa601d42438485082a0d341ed83d50fd64ce203ac8bb0fa61bfc0c5824b0cc6312c12c8cb10e6201d41708bdd1e4e0a5c53548bb98960964658873111751f4e0c5824b0cc61cc46258259196201d43e988bbaad6063a3e9c2dd17ba2a94549820123020254838472d81363d42173c73104de096403a818b0496312c1db848508ea00ac23e87030df60b9c2f488cd1cae46048c386f7080e32c48c28607004a0a141628a8114d607641eb81f4855f1cc412c807518960ddc157870301ee063c5ee828514d50abe12c83770316092c00e803104de1eac39690591d061e4c5db873118961214017840301ee0f641ea818f026a2f745528a93055e2a52396c25918960ddc243848510ba23842014657816a13c43df89e686570bc453942e780620074a0b42598e5a01d412c828514e50966625825905621cb403a818b05ce0bb454b42e785ce07ec372872d0656087457a865712d625d40c58c4b0a4e2bdc4d0870d0e9a0cac10e818b0496104ca04866b88ae1b3a293c41708261c8c881432b8316092c018801d06561bfc113432b84b2312c15842af8402443212cc2af0e5a062c1738c4b076e1214017870315f60cac55995d90cd6096457c85271596210c578866128ae04d419483e70bb25092330c38322350cae37f8af50e062bec157847d04023ccc3988cd107360ecc16e8acb14025a34093805c84b31cb43818afb0dfe2bd43c182af03160b9c62583b7082657643358af90a4e2b2c421830d0fa62bc412c83e70bb2337426e94f10e1a1cc45778af717ee471428a91de84b3009423e8083171d01d6396818b05ce312c1db91a10cc2333c03a8731233609640fd832b15f62bd41008ab32bb21fcc66e919f117640043358cb71a322b2a45dc02508fa345a195cc4b05ce46843988485005e0cac1eb83d907aa063c45d432b8cc2312c17391a104b2062c3988b7b08060cf416d818f17ba2a941008a9284b3312c243866108ea333c8cd818b049600c400e802508fa45dc5aa8227200209645a18b7b01ee0f6404495d484b31984173872d03161b9457a865712e6234c129c2590656094a667c66118961cb40c58ccf0e062bd41258031003a089453981ff22ed333e330818b0496312c018801d0e0608948bb85e9119b58b40fe81ff157d22ee09a8cce8cc31bec3308c4b19c1198662582e7234219841db8417082a22ec58886bf0dfe31a453b92dd073e2b3a45dcc4b05ce1b048d0472d85ce312c1db83e90e5a22ec8d088cd193a33868cd841319f2466264ec6c10d7e3132466c18b049600740188c9d044e07ec45d872d05ce0d7c3728259119a50244af8d150cae2d4a64ec8bb18960edc396807505ce4684398818b049612140178c9d1a1a3444aec8d1516be2d146709077288e2b9c09a8d198706444268bc08f010641e268ac3b7108a0e546858d13a88e2b8a688c3b7158a20ec1ca8d0f958e511c5584d0d908e2b84684d5d9158933e6223919c994332845b1884116893286423883b168d2b86423884916bd240e6508b5f10922d1245dc2f503151cb61738c4b076e1cb41f691a08e5b312c1db89030e5a0c3c3cc88bb20b21f643ef8ae107222b8c41f8ae895c32b843818a8a95c320fc6708a9091770fb4730472d98960edc396818b0496198c4818c4b076e121c23a8417005611f465f83ed1cc245dc4a9919f082a467430188bb15c2007420a802f0826035406b955503ba2d0460e89678a5e2ca245dd19d233e141c45d90d29207062c1258c4b076e121c23a8417003a1054015847d005e1eac3c6926f2812492419c866312a6141406a83ed233e46748699177117713c418c8ab68cc700c400e8663044d07de0fb8a5a8e5b0fb472f41f7908253dc534418b8e5a062c0fb926f28120ce41bd8a4b19f20e3c526418b8e5a259ca7b818a8ca72b8c241c38f1585062e1db86e505ce326c0fb8d0d0e5a1c0c20b896708261cc4881865314ca1b2c5868b591896343c684842716662a2c5a78415031622ec4818657074614940fd8ac3067e120a687c4130f62399c2138b3283170edc37282e7193607dc686872d0e06105c4b384130e62440c3298b6110822d0453286cb161a0f1c11c8b5904de312c2428475082a00ac23e86f70c62189c68481b10b72109c59985250ba6036c1a58a3f05c201dc0c54653882a0d8c41f8a6916ae2a445ae86cb0efa18cc58a865312be269c1d189b90f7e2b1c4f58545133a2c9a686c6fb0e5907de39681f719360b9c52786c915f21b9420b841508261bec36586bb15ea2bac57b877d0c66194c4af89a71372275caaa8aef084e14e48e149b986d21c3a1a3c797068d1cb64b381f719360b9c37283b7082e104c3968cb90d921cc436186cb0d76313462a89b915f2149c57a8afb19ba57d43c18633108628bc2dc865315e225ac2e892c715de109c07185390a3126e61db8c9b0e5a1b2465c89b919c2342e5b0883b16bd26e662589670e5a326c39889b89a13104c1f691988e5b259c0fb8c9b05ce1b941db84170826293c5338c57193e211c3968a5b14c21cc436393e10d7e41dcafa8a510ebe297c51185b90ba24fa43c1863314ae273c329842701c614ec4b592c70a31259e0fb8c9b18960edc012847d12ce293c5248d0b14ce) (ReplayFast.packedGroup 6 0x312c59d884110a62d5a27dc23706362f5c1db84fb16a62114423883b169e2cec5ab85a108d2224c32b8b069127104c36384548caf2cb458e852d1ea513ee03a83b718963d6c27d853f8fe22d7a27dc3b700ea08dc625824b17ae21145628cb707462a3a11bc18f00ea0edc20b853f046e19c49b3811518961e543ce879b0d36327457c8afb15662bb42a288370d860d74a7f8afd149e26b49f088d123c22a5a11bc53f063615ec5eb818f082e104c57a86bd15f6169c2d48af115da1e1c4498a4f0d7642a457b8af918ee150432b8ab329fe269c11b9325063213ea449c18f15ea063c5eb831b0d7a2bec2d48aed0f0e169c578853f0af6195c559820111262be42a086ab1275224e29f818f0d7a2bec5eb831b0b4e2bc432b8ab3040201d43c6880b0fbe2b2c61a801d057252348864657831e01d41db87992bb2202c57c87d9107a2bf229fc18f00ea0edc29f865715f5220e31986588a7f220c18d857b17ae063c2d385a915e22bb40c78af503f600c400e853f15c22be4975889295c31e1c0c78075076e20f42a08afd0fb222ec4058af70f321a74559893b846e53fa29fc18f15ea1e1c0fd8075076e1a6c29f8af9107a150457e82370fb253fc4058799156514fe34d8af50f0e07ec018801d21521adc363822715ee2bac3dc86330a7e02bc32c893b09f5220e18d8bd7031e01d41db84171106169c3ca880b15e219a43ec8afd107a1afc57c4883831e2bec35ec075076e195e3f88f5a8637063c03a831b1822203c57d462b88d22bba18dc075076e308418d4469882a104c64c431b80ea203c35e8bd7031e0edc242802f15c22d7c5a2883f16c618ac686831b18e632fc1548cb502f205f4a2389e908d204d218dc1fb16be0d8c5708b45082e104c10982170d760c0c5628b5318aa1e0434e86330cb225cc4af8883134e0c6c65f83ed015e07748cf85070cae2c92686c0751eb60a4c5474cff87ca1c9c9e74ce1876e2d7c41f8b63031e105c018801d082a0894110879d25ba335661b8ae68c5701d423a801d0c562fc65f88a8e99a31e74338462b876e2d7c41f8b6315c22d14012847d196e0c0c31583e50e4e08e483b808305c118ae1db8cb706062d7c41f8b6315c22d14012847d0ea618ac0e9928d14820bbc66a462b999e25ac52085d90c5532de1db8b5f107e2d8c5708b4500ea32dc4f481dd199e33443a9896b14820f9c07385d90359334617c8826999f009423e8083251a1c9c83b4cb7876e063c6398cb5838a3c42639ca6715c22d14012847d18e52f465708b45004a11f451c89e917a2299c0e28f1118e7074c520808305ea3b0c03c8f3b05f2313a5e8c4752b1e0c0c15d92ab197d1af66208c612bb231845628cb506f61af43e346cd816a109c86e46bd80ea312c5a9801d005e1e4459286bd13d231cc5e880b521d2192487386cd21c2151c58846bd8f222c941bd841508261f2caaa850f0d7a2cd45888b5b0a5a109c8e14cb5958a01d46258b53082a104c5338201196a0df449b8b250f9655548c18b350a5a1b1c5884cb5882a31cc64dc7910a0931ce4f4801d005e2c945e88c729897105c6254c6180ea105c6308c878f1e1afc3344c2ba5ba30aa630c031003a50240da822698971e3c3384c4180ea203a5f8c0711a412f5e5f88bd6982301d461083b692d706ec4b54bf1831e28041db8485005e2f745f88a1b109220fc5078a210f5a215c3ec826f025e416447e879913fe0e3c4fd4bf1831e28045ee8075076e2fc4507884110a628825f8c18f14022f7443389cb0b3e2824017801d01a2121423a841508261b9ca04833f13f6149405a8a0b0a6243825eec3b7090a11d400e8415005e287c2da8845143624dca04879117b7033c2854bd780ea0edc4078c21143d2ede08c84531f9d2d0e3cb84150a1525ae03c8ebc91c300c400e8795188110160b38169080a577c1ea964e90bb11d400e806e831f063c1de818f0e5b1cb420348278e4e1d2a396c02508fa0bfc332d28d062d0ef623a801d00e208f61828406831f08f403a818f06ee1adc1de830510ba03dc245874a877b08f40c786c90d7e01d4018801d2a362c844a083bd148e2334793429f8e5a3a920c7c665164201d41db8827031e062c17f83d705f603dc1b59603053e2a2c540883d11c21c9c54848278cca2c8411e8075076e209c17f873907e60ef45458a6b11c22a040ec8a2500f23b0a470c83d10862a443838a8e904f199459090888ccb01d400e83050cca203c6c082b68fa701bc15b4665860a09bc11e8075076e11d4018801d082a1d2c3e982590f5a0f6c8b6840316f60cfc1ba82b72556360415982270cca4164286882717ae097c67f8b448fa711d400e81df031601bc84445b18bb24bca14fc29f268508f603a83b708ea00747ad85b1060a01c41de823d06ee4ccc3f88a8e847b16c423a801d060a01c417f802508fa4a3403a83bd268e08f45458c610fa62a4445dc417082632d23e9c075047a16c41828475003a01c41de8a47076e121420b802f106e20f45478a812bfa55044fa8c870d5630445424663880e0edc23a801d00de36049af880f04b116c603a874e847b105c209823d18d60c1c3a343bd85264052173ca6716222d4c9698ac4855f2fc41de407580ea326a12cc259055e2d1c41b8b44855f20f44218b6284b32d7c5b088391681062e012847d0b61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ec18d418f842e04dc11b84fb07160e64157818f00ea0edc57d8ab31eb61fbc87180b1016e275c49b8aec8b3f328457e8afb10722bc227dcc41046e1e341c587ab042e04dc2428475003a00bc373806f067241643ef813309f605640a18fce89f742f40a38fc287170abc11b8217026e0074017838a870f0abc11b8217026e007401783870717035c49b80ce870f063c1c5838715f608dc10b813700ea0edc1cc8c20871708dc10b813700ea121423a878d0fb2325c40483390dcd0e1e1c583868733121423a84150b6a1e44285438b875a085a1c3c217055e0c6e1d28ac4855f502411bc217046e0e2c1c3838b055e0e6418d85cd061e1e6464b439987160edc422838b042e08dc615438b842e04dc11b818f181a063c57c82af04de325c3cc874e86372edc3a742af805e085c09b8485046e04cc0c783b707322be457e883715f613ec18d838b11060aba1c5c18f07320c6c5598af9076e2bf441b8afb11aa085c09b801d005e167c06b838a86370edc0c7839909f62be457e883715f62edc18d44fb975a085a1ccc3b7042e08dc4af8217070e08de10b8137031e01d41db801d005e312c46a839917ae1f7c11b908f01ae173427d4399876e063c62588d5042e04dc03a801d005e2be457e883715f61f7c11b908f1566035c1cc48d595c22352625c18f076e105c20a92dd189631844818af919662bea630c217026e01d424284750f2e16bc4074c4b842e04dc60788fc98570e4c5734c0f890a00bc09985b1025d2f5e6858845107e2d8a5d6c13710b90c6e0c783b7061e1e6464b8afd107a2bc40178217026e121403a82370266105420982af175a0c6c2cf862113ae2bb429083690efe02cc4518aee976f01d411b8217031e0edc407830f0f32325c0178137090a04cc00e8bd715fa2b2c41e8af10b3e0344578813708ea4aa45db4bf18daa4e1c9d24bb7976e32f47f1813d1f9d2ede0eb8bb7145d2f5e1878799192e257e41f839315d11d3e10b8137031e0edc00e802f08261d3c06b80cf0f2e578c441859f12be2b845e8c7ad0fb2269e137905892bf2bbc5788535107a39b47378c9115f9220e10b8137003a00bc06b87538f2e1054282474f831e01d42e68ab30733203c1c5c3b7031e085c137813708ea00743a78afd107a2bc42cf8aed016e0e6456593ff0fbe0e2c3a990c502a601bc7e14753805e121409784150826075c0548525181e43821c5c02508fa42f41c5813d145e022486290510c42061c872474f8fb21eb409b848508ea00bc82c87970b5e215c097839911fa2b2a2e6c3b7082a20fc2e687970a15173603a880f042e04dc1db848508ea16bc2e683ef074a0e4c8628ac71562188497945cd826e1214017853f10ae04bc47e8393156202dc569453f964e02dc56344fb874a2b0a1c3c39315c50c6e3cc9466846f1e641c34217831e01d41db8485006200745eb831b046e13ec5e88bf1042e14fc2d385a915c21eb43ec826f20b24bfc470822904c630aa29fc69b03f600c400e89031eb616843a78c57044e327435a8c55046614fc4228b250efe15141f685cc8e9f1a6c20b84130d861b2c35d8c4d18aa1d3c4af89a70ea621145928ac50a8a53fa3a7c74f108a2c945a986330efe19623a7cb4f16be1e0c441421797e22f4411b8075082e1d3c3348795042e1d4e56183a716bd1bb613a8d12842f01d41db8bd1031e1d3c20b86690f2a3d6c11b89030ebe1de4959863d09f607ec2098845107e34345928b630502085c45d93e10dda315c6678c550ea6260417a86a50e5624648e2908d0a8a14bc9654c2b997e540415b474f89f600745f88031044e08a403a83030e9d304620b94d897e32fc403a83b717a22f5c18d82370e963d6c27d8219042634344228b4f0dd22a2a5f8c075076e2f440c78bd7063608dc3a58f5b09f62fc410e87f119c12fc6018801d044a0fbc3f88c731e212f4663084fa8f43462432bc417190d13ee27d95d909f608dc18d8bd7031e01d41db8475003a195c422874b17a22fc23a5c74b076d195e27d823706362f5c03a83b70cae1d2e2d3879926162b8232bc3b700ea14fc7ad44fb80ea0edc32b874b1eb614fc32b84fb0c7a1d2c5eb831b076e08dc48185a10f42105c20a8845107e2b146158b628e970edc11b865717ae0c6c2d385a909f601d43a5884915863044100820312762a2c18182bb02e232fa608cae108ea0fbc1c7914115c6535447e474b84de0edc57087ad0fb241643bc94f715762c645a08aa10e96296c10086ab05d61cac2a4852f13be56f4594474ba9ee2a8413787ad0fb241643bc8075082e104c35d8b3d046a105c20986bb167a1a741ab8c11134a25d4a8683a30e1a2a04181874a9823104c3df854519822c0a570cae1168e20fc5a04ae1909221045b0493b94b6212453246cd94b6210453446578cae1e345eb831b0b4e08dc03a83b70d9a1dbc40546cd8f1a1eac82c88530fbe31141c78ad90d7b2104574465789f618f411b83b70d7a2b141ab878911262c440da8a6705ce080435686b716b608cc319865912e6234c1f6825089f708dc18d8bd7031e01d41db8417003a00bc209865709f624ec6258b53157e297c423883b16762d5c35d86c90b42224c2348b4b095e2c745838b2d13c60354366493b98ae24ec5a98845169d24ee36181148caf105c2d38657263a2cec4248b4e8caf) (q (ReplayFast.packedGroup 6 0x2d4c287837700ea2c4420c8991164906d61c5850f06ee20541db848708fa104c41c81b5167613ec4499409163a2c1c12881e1095e10d4ade86b7154a1cbc5968b4b0e2214b421391f484a30e2c55f8893160e13ec58e801d005e278c06a8547039302d477241b58a1e48c41db88390a1e0ddc0e48251036a264458c41b58a1e502427d8377156e01d4018801d082606d47418a550402499a128cb0309f62bfa0e4c3b71072143c1bb87a500ea10542098419160623c434d86b70d922c24528823328122ad418583590402072458085252b7a51cc06d89d914621e2c1e988e2839308041ac8233076e20e403a84191606167c46981c904a22764172851c8b3f25f453189231531072603a841911560ec40e48a77036208f2287c815046e01d41db859f09f62bb4175c38b11262bd4173c41915d508de03a83b707d208dc40a883b0b3e2f5c44984fb07162c44592841916a508de1f483b7046e2d8c1738b5f05d62d4c287869b0d3a22ec62a450f846e2d8c1db82e712060fa45af836305d62d4c2878c4d08d22cd43be841508261a043938443189e25f44ba88d3134a1efc29e852f08aa27a459286cb133a315c562820114391a0611b8b63076e0b9c48183e916be0d8c1758b530a1e31342348b350efa1e8c20a907728fa290457383c5061a038c34088f713621efc29e852f13d22c944ce838f15891a061db8417082608b426e869918ae315436582350e9a0bf4627450f96be01d41db841508261aa420c8b25066626944d88975258e110c83b8a4128fa2b9c2878c991669143e3d1853901c656041db8417082608b434c8c55046a109c62785190b7257d2221c70d0e4e1c846278c55046a2632199c6a90efa104c38787bf13d214e4af18b3485d70bac1db83e905ce08dc5b186f518aa240c5af83630a1e0ccc62b84dd189a0f9439393e1106241dc3f285b90ba229045738b35078a0c3429c842701c62e62175c3b707d20b9c11b8b630dea31544818b5f06c6143c1998c5709ba31343578075004a11f462782eb04ae110c3869077148202243d4444391a626c446589750cfa1a043a884430f7d1ea603a84130e9f01e484946f58d6a22ea26ec233045e31542938c4e86670edc20b84130d763154199823519fe313a199cb5f076e313420b84130d763154361833309ba1d3c59244dd8d46151420995bd0de90cce5af83b7189a105c20986bb18aa1a8c36187a313d215443a78b25066626c426e86f58dea2cd226ec4130ba213749798a4117522b9a3a7c6c3082e10543cd92b325ba1bfc66a450f88262da2173c38b05cd13ee00e8415005e24dc3c889910e9e0dc45ed42e7846e2d8c5a98075082e105417386c716221064592879125ba13ec57342e7846e2d8c3d48b5b13360b9c588850f0e372b145a98031003a299c113871a85cf266c5a980750062007421f8419164a1e449b0822705cd1ea635b88ba8d4f1b1c59c44fb871e502456242df8f2213ea11bc3b7108e08dc16f8ca127c21f941ca8ad889f70dc4066832485bf08dc1d68d1500ea13ec1c588930a4e211423483e50e4e4f8483b88310ebe1f343f285b927d24d8416f85cd078a1ea452a8b1f13b62c5c569835f0466038429d86a68f53106452f8b4b13c62cb456e835f0466038429886a7884e0c345cc42df94a22bfc58389d916022b3c584835f04661e1407087a909be0c341e088ee846f0eb468a8075046e0b7c27d88830d4e224c1c588448d4f01d423485b120ee0abc3af87cd27d2224c1c5870d0d4e294457f8b0716022b3c390878509be0c345fb8b088d4f1c844af8419154a297c5a589e3165a2b7417587a70d4e21d24afca9b14aa2c7c4ed8c7d162e2b4c17587a710eb038443a488380ea48342878845055e1d7c9b04845962a2d5c20c8b2685bf0edc423841319422a8426e8b29036a0edc6508a5b108a0d7c11782eb0d361adc35f86c7167a2cec58184272af625f44698256846f34541db884705be32845508a37036a296c11b8845908a2cec1c5c809071508de17583b71942105c20a869b0d6e1b1c59e8b030f4e08dc49b879113be4b7406e8ad910eb0c344cf48458c7a296c018801d133622ec1138abb0e362cf216fc3ab05bd13ee20a87910e9e2f74282438ba41a1afc63242df875a345403a8031003a1054012802f11260e2c5ee89f5140a202416f8419193628221c5cd1511260e2c27d48098dfe195a3a7c4150b42326a27dc0750826384c27d46e7954a106454d45cd9476106451944fb804a11f40448a9912d628c21c5cd15004a11f404483e909f60e2c51281b505de01e41848ec089f7105c20a8aad074e0e545498a950f264b721c5cd15112600940ee81b108fa022403a841307860e2c5228a31139a11a40da836105de28d443a8a230f52038429d88a1045e23b497284451bf10e2e68a889303ba01d41db841305de01e41c589eb162a03746e88ec11b9a3b141818445133e327a1c5c079112607742349447072a0e2a1ccc41708262c2435d8a5087172b3c4ea8ad50a763b221c3c275189d0c6e11683b7082e104c34c8c55046a08cc6278c5707ca4f3a157c3e7163508de03a8b190d7e106459d4217882a063e3cf850c81632ec455b80b113b501d61db8075042e04dc11b8387055e0e2c27d83991eb6063c5b187ef21c6141c29f418f876e13ec0c78217055e) (ReplayFast.packedGroup 6 0xdf449b8aed08322bac36387ca81fb2acc00e802f13ae03f457680d50b0e150c05a90fc81fb0e2c57a84150f221a9c286936115d602bc07e8a4e836b08dc0d780eb15fa059447e8c38811b03ac11b81af15fa040c27d846915da2bbc3c2808d03ba275c0da862128122acc1ad80b5114506d60ee84fb003a00bc61484fb15da07744eb8531076e502455980b50fe643f2046c1af046e040c27d8aed01d62bf42348aef00ea121423a801d004a11f40178a010b6a16340da940927d212bc0eb8ab301ae1e3c34d808300de02dc57a90551f921064046906121ad06d65008aed003a00bc4eb80d1016614c487e41af820603ac2428475035e13ec0ef85b503be00bc00e81e101a211d4037848503b204bc59f87b9144227ec47e839b13fd06be08180eb035e0d0c1ed83d505f62ba43c9839b158d06be0d7810306ee100a0d7c10306ee03ac242847500620074017838b060a0c1c5908941035e06d40e881fd288e04d44c880d50b5a05ea0feca9107622b1a0dac259288e2a441da8a20835f0c141f981d503b61214017831a82070edc0fe8843036a040c0d783f3090a00bc182821703be0c6e097929104b309644fa83a114e109661da839f13fd085e12c8a81288e0e7c56c41af83b207445078305076a2a02081c1b5076e07f442187a301d608dc20b802515fa2bc410b89d706d20f84565830d020633740e983e70bb20abc38687270e421ce439a9255181e06bc3af8c4f18aa19a406d83c9046a2bd443e82cd92f65432081c23703fa0edc4218af1042e275c1f08acb061a0da40758afd036a0b943d181b1145e03741e582cd06360f2c06e830d06d20b943d1887d066e23444408103149e0c0c17e838714e5040e1b482570f6e040a166c70d0e4e1c846278c5500f20b321f0c0eb046e2bf41db81b10fca4bcca3e85b127c216e42e88721145e313c5778c5501ba0f3c11a847a842f0edc0fe8843046e2bc40758afd03ba303c47e8434836b0edc0fe8843036203ac11b81b515fa2bc410b83e10fca4bcca3e85b127c216e42e88721145e313c5778c55079e038c11a847b13ae0774607838888f71e8c1b4853d02062284963851711d9085e1db81fd108608dc0da8af1042e074c6064217846e06d4565830d076e07f44218af101d62bf43d181b1145e0f2c21a81dd13ae0da406e839b186e2acc10b88a111da08b426e8a4f06da084c134421786d211ec05781030a922bb42d0821688f70da4246862a886b08dc60641b5876e07f44218485004a11f40178435036a11ec12c8a0f03a228dc0418135261e2b6455080791a060bb48b68a5a88f711d400e81df00de0cca0dac0eb090a00bc23d81d903be04bc0da8a2088f70edca238258886b0edc0fe8843086a147423d83b3157511ee0ec847a8a3b0f545bd447b826e00bc242812f25f110d607583a115d20f6c5bd83b315610cce0c58dba8233046403c8bd31f5507f6075823715f22d841ed81fd06d6100c11b8af901d62d8418282ff15161bb455441fd846e2be45618333158608dc57c80eb16c20edc3f983b3073645b450d8ae314ca1f9447e93e102ca2aa41768f42836b0f6c92940eb846e0edc40a81b504b203ac41b8af903fa2b0c21a81df0766286a21ac3b7106e2b0c2038333860a0ec45454251951609d457141fd836a08dc1db80eb106e2be440a825906d607f421a8ad7076e20dc5718aa9080e0c1413a8a8a83fb0edc41b8485005e07640ef812f14360e8497c8ae281d70edc0da881504b208dc2428475003a00bc57d81fd04a203ac19981d903be01bc09785b5143e034459f4333876e06d440a8259046e2bec0fe836b086a2aac19994fb26be0f541e9c30515ce09d45474333876e06d440a825904a2121423a8c5c81d7121423e81e1002e03ac317425183fa06d45af823715f60edc40a9305143e0944b6a8c6906660c14183885d151e299c03386af1d610cce40a826f046e2bec0fe879f16f60bee2438485069a0f5423d42518826115c1db8815036a07f417d89e90f3e08dc57d836b16be09bc2438485082e104c63482510aa22d6c3d786bb0a4e1ad482c8a6715562d4c3f5822f07aa290c172840285f710544ce42518cea0edc40a81b518d22d7c243847d13d215441288aab0e5e1c447c34251846e2bec50381fd836a2d7c11b8afb076e205420b8413158a0d740fe8b2507a61aec5ad82510d361b0c3658b5318d20ccc4d2897514c60bec5554251876e06d440a841300ea5b5412843d3836a0edc40a807507a65b54634850f8826595a1e9c1fd164a06d456283b7102a104c1e9845714ce2d4c34d8b5f06ba31a436783330a4e26b455588d123c10f4e0fe8b25036a2d7c11b8afb076e205412c8487003a105423e802f08261ad4360879b16b631a428585050b42033c1ba81e12bc610d459a8aab0e5e14e4213871123e907f60da8b5f076e205403a841303fa0f4c5b486b504a10f4e20b84130d76299c5628031003a2d4c11384190d56080458886b91e6507f603a841303fa0f4c5a9841919822c421e9c1b5076e205403a841316d21b0c128d65718d107f65ad8ac5076e06d440a841314ce09445b48c69036a2d7c3c08433135a23442a282330d4a0d7411b8afb076e205412c8475003a2ed498481fb03fa0b9454786ff05764d7c037425196b6104c335871a836b143c918838b036a))) (q (ReplayFast.packedGroup 6 0x2d6c5888b3504830bcc120411d823a0c1c11b8743023a0c1c181841308b2091c53b8aeb07562c42356c41308b2091c53b8b071a4241745ce4237846e023457d446d811a03ac5b143d396a62bd41d38abe87a3329c64290a301323ee21e4c4170ef21e0c3bd8671169d0dc61b8930901ba28fa1b8d3091682279c51f81bd25c90c96516839b1451095e5808aff0fea28c20c7ce13188d047608e808d0e86063c107c413048e31ba0c7c11d011a1d04107818f03f6045408e808d08ea007420989ef060a0be41238459160e2bac54c81af20ea01e4518823f00de049c1ca8ace847f104c22c8115048e2c1c11f8d012c6a4d12107c18f03f604540ffc413048e116458381ff14ed063e23a82571332047404684170e82063c60892b32c0627bc107823f0fee0c9480891cb011e422a192c413048e4174756423f88263d6cb0f823e841f121423a83710b59063e1928413082e0474046873b0d22095c41a82e50062007411282f9031e083c5a58b4f0ef60f4a107c413023a023412b8031003a08944f782270e8211d44cc8485082a06bc628820f0fee40fc1b885ad180e30b21b8c625062d0c962098417023a023439d86910e8211d412b8999090a00c400e887110e6216c32b8227044a0dc43c989ef05f20c9460383c9035e314481f87f7041f083c8228cef24110f26046883516762bd45ab8b4b154a072c1af83d1178a1c449b24257823a023420b84131e6606bc39d87410d22045463a8b4a835f1a84356841708261cec3488c6c823b105c2098a6704ae2d4c1e4846d023a3ccc3508b5b0d221cec0d7411d88da095c5a9811d16be299c10095e1158911b61e4825716a604745af8a6708da0804684446d823a2d7c36383c908262c4496f8f288793095c08e8b5f0062007411383710f260f243a187c6879304745af803104ae0074af0822684af04745af84170f1e095c1e48bcb0cd21d0463343c9823a1afc5af4257823a2d7c3c78417086d04765338257023a0f24555822f106a0b9420b84130e761d043a1846d0cd204545ad877903f60f4e3528b0f13c10f2608e8257006200743a082f90e86304411081148493115c588411d846e2bec17f823715f603ac5b183db0f5a095c53383670f460b9420b8031004a2aac0d7822f28fa20b4573875f061a0f2421b83050dea07ecb01824916b6047435280db24ca2e0212bc6af1556095c11b81af01d62bec5b1947d07a5095e53386af155608bc5a986ab04ad1abe53386af04661ade2938b5a8d5f2d4c53386ab0d5e095e41a8a11135a23441b382e504ad1abe11b82ff15f5122624493828887057422146a787ca560a34cc85f199d1a062a08c148cd70a14a97465b892a2d32315c44f0cb5187e25088288c1f10443b445dd89562d522ecc3ab19f50c2e226830a81f703e407d4185907206122e8c1d12be110ce3bf84328b6308e448845a190de57f22cfc78d10d1139627285dc8b1b0f6c701408d8fda02322bac28f2791151e1458b90827304e43ee45458936385a28fc28f2c8d1476149891683c704240f14517806e5992287c559154513ee92f851e883b00fc20e44dd892e54c2246c49b2a5111ee251860e88f3125cacc446980aa15d2221c4a12a6510d6250929487e712849cd43e1893a52821e7c47928fd0f2e09f94a4870f04fca4f437d8c3e242a006c14700190d6e250884e813f113c04f414d8362053219bc29126b10c6e43f94c28617124c4da42fb893a5972175c44d252d03ee01f80fa85cf21fc7d941af811a06ba11fd05d1d6506be2098739048e116458840fd95b206bc540408d81fa0234012847d04b208fa16fc41308ad0abe012847d04b30bfc1de8664847f03f40468406842f104c70941fd85fe101a0eec8cd14be292c1018a46835f09d4550418f845e08cc55340fd81d608dc03a8417082a2bf40c78ab3035e0e2c57a80fd08322bb43c892dd187103f611b81af03ba2bc40eb89d7031e121423a8aeb0d4e16b40e380fc83bb06bc11b81b589f62bb41758074835f0edc11b808d15f2210c578862f046e0edc57c884315e2063c559835d061603ac57e85b90ba217645778a2f1872038c11b8af90f460edc0758afd082e10543f292dd28fa4f843868721189e31541e7823510fa0cdc4bd89452a1a53bc57a879b15d9063e075823715fa0edc20b841528122be43bd884315e2063c0d792dd181906be11b808d28122be43bd83b710862bc40c7848508ea1e7c62e418f846e0edc0758afd0826063c57681af189a11a457781b50ebe1e741578af5145e038c22a823715f214bc1db80eb15fa1a6c3658c5706ce1efc4d989a50b7225d4221882a836b2be4626846915de14bc3d1830f0f5a105c20a905925ba1f34565830d2daa1a6c64e86cb0d722bd462b8c550c660d9c4b1823e835f08dc0c78aed00ea06bc287418f882a03342d0818e835f08dc57c83b7061e03ac57e87ad00ea105c20a841915ea1e74361905925ba315c5658433135a23440d7937d13ad06be1db86c318ae137411b8af906ce1a6c3d1909904aa28bc0fd8cdd0e624d9a081c99b00ea0e2c36382df03ba2bd2046c237090a11d40d88103035e023457881d7036a16cca0480fc836b08dc0d7810307162bd403a81b513360b7c36381dd85ce2bb20dac237020606bc0468af103ae06c455981b501f9075e1c58af500ea) (q (ReplayFast.packedGroup 6 0x25d45318aab04725a3210dc0c5082e104c35d821b0e6e31aa10dc2410d9603141b986c30d921a6c20b84130d7609bc075883510ee218412e821b16b62c445af8b5315ce2d142a59517134a25d49b18a632bca233c55585bd1482349c59a421b8d361b2c36486c3018a0dcc12080eb10ee218412e873d106a047410d81b104ca2b3c56e8ae315b2152c26c9517047626942c5936313fe0614a6b8a2c84cb0fdc1b988770f4a092c012847d04ca0e645838b0304d2020c5189549030a2a644e088bd14c509a6018801d004a00bca6b83a1049d09961fb841708261aec1b98475004a11f41d0839b04ca535c0ed80832a9236ec955958f064a2a4c5618ac113a608d43bd896084cb11d400e806f13f6084c15d421b818a21dc39e82410d960dcc08e802508fa10041ec83d70baa0acc109832504ca0e6c55a8a9304362aea132cacf15b22a5410dc4d9043509765b18b61162a2ba45ab8b470a96136412e8bbd004a11f41ec83d70baa291410d8aac84bb20d40d8823b0b16161c1cd8a21164e4c1456340eb818a0234075916d16c5090608e8cb917ea08b6012847d251a175484b8737005a01d2062c6c30d921a6c08e8475003a009423e8237106a1cf439b8241018a01c40988a85151629cc3be83630f7626c4484822d04724f5416e422d803a11d4038802508fa4a3453590891742193c12e40c5846e1cdc08e802508fa031494685d5212d03160628265058e090411b8737106a1b2408e841508260bbc1d6822d06ae0d8c1b08ac316be2aa44f3832704720b8c17083dd142e2c8c5b0834b147e14a4599852d0fe908b60628265058e0bbc11b87370d92047435780c504ca0b1c1778241046e1cdc08e822d0afe2aaa116c11d0482099416380c505de0eb411b87370e7a20d436186c90d36105c20986bb08ea00741e487bb134a25d49b183bf07c20f745538aa5153a0f143198427102a579c33f88790b7208b46dd826900de074c5ca43dd84724f1a1e2c73d08262a9c5528aad153a217c2138aa1066a136432791ea877f1a6c11b883504821b2439e83c90f7626bc4b289a526c6047413282c7018a0bbc1d68737077e0f14171885f144e2a840dd854b09b2186c2dc839527e62a521e2c2dd15590efe0628265058e0bbc12082370e6e047420a84132bce16e416e8a270b8a2a74294833f2b550eb611b87370d960b7454c40c584ca0b1c12082370e6e1cf441a86c30d921b2c34d824b023a0eb41cc8b11161a2c1c3d383c906c618cc3dd89a5136224241df81cb037607040e28b03146228144ec885f184e0f141f080c515fe024c58087cf09be38d444243c5a336193c8da43bf86c619645e283bf2a922a621d6c11d08260eb48cc91a5089a469a1d6c265058e090411b87370e7a20d4364869b082e104c35d811d084a0f145ad8b5907920d8c3dd89b112120eb416e8aa6875b2d641b18b5b046e20d403c8bc5147a0eb41d381c507c21a3c5608a3913c90f1608e8425084e08dc41a86c30d921a6c1e283c307ba01e41f08a3f0aa219661b183f1120e26a43dd877b0efa2d4a2a8c1bb038a56f44e643dd878620d45998b35165a1dec1b187bb134a26c44ba890914c60fc459b81cb10be2ca21e2c2370e6e04741e28b35153a08e417083dd072a2b521e2c241046e1cdc41a86c90d3604741f090b72a922aa45558a270ef60d8c1e281bb0f76146698b83f0858f090411b87370e7a1b0c365841708261aec08e8af515ee2bac16383d30aa2146454b857f847242dc17045518826466432791aa8a33109c57783e1145e01e4212d079088241f21f0c415082640621e9c413005a466467c919a858f1b2c575841708261aec57b82370e7a047420a802508fa0b1c0168083066a109c80c8aee866b104c7a742c78d862bd420b84130d762bdc31986cb15d61b2457c82370e6e20d434d811d07a62bbc29c84272a2e26944ba92c70cf619fc163822d066a2a5c28c82e305c20f8c57e85c5145d0f4e3658aeb082e104c35d8af70d922be43618af515f6090411b87370e7a20d434d811d216e56f44eb89b9134a25d4aa48a97046a298cabd8afd084a217c578855109b2071c11d857f1ea23de41f08f7a84cb090411b873d0d9604741e9826515d6196479586bf812a3afa1e9c02d1e4d09961328241046e1cdc39e88350d921b2c08e83d3161a196417786af85ba2aa232cc41322f645e4220917687a71b241e4869b06c61eec4d88909135a25c41d386c30d96105c20986bb04ba0b745498aa7154a2a641b686330cb21064a0e8a9a84cb090411b87370e7a20d436186c90d36105c20986bb023a2d6c5af8b530c660d8c3be87bb135a26c44b889090cb200b412e82dd155509761778bc522f6024c8374241846e1cdc41a86c30d921a6c20b84130d76047412e824104260f4c13286af0d7e2d6c5af8ac5290a0e3c4d282dd15ce25d4555944714c62d8a35fc783074e2b0456183630f760b744d28a93072a25d45318d0e8d5f08dc41a811d15f62be457b8ab3290a0e6c4d282dd159625d454b944714c62bf2132c11d004a11f49ea928c848309940fd82370e7a1b0c36486cb0d36105c20986bb04de047423a801d004a11f40388dbb005a4a340418f5b1a4e1abc5a58b07150a2bd41208b2c8d5f08dc41a86af150e2a2c5478a730c661dec1b1950b0cb11abe20986e915f6) (ReplayFast.packedGroup 6 0x1dec1b18a570f7614d44d789650fee185a0e1c5b904ca295c2de8a6927e60e545264185906a103420a841314b621c443b885f14ca293c534877b05de0d8c3e783c70f7629244d293632bce53e42dc870d05ba56e42948a570b8600b40c2829f259e2f320c2c7a70826470473486790a2a2212093c24905ea0bb40e18127030a149c57b8877167906165508877152d049e12482ed0386090417882f5106a08dc0938a9710c221cc0e38aad15520d9c3bd89e1134a26b49b188d1030a289c12a85b90b7a099454e4255906a57bc1988254824f20d408e8475003a149c57b8a8710c221cc5ae8b590ef627844d29363030a28f419795e515be049c3e9432f8b7216f41328b2e84831adc55541c384920bc417a8835046e1034119824115f6218443b887305662d8c5a28b5f06ce0f4c1fb87c1038626944d689af013a1364468896504aa185c58881fb065e56745a943f7968a14d41638b348387090412482f515f621845b18877168a0f4c4398b5f06ce0acc1788835081a1f044d289af26c6259430a81c3065e24021e9c5b90b8216f452082651669070eaf2861b03860ee2197c4a126c625d43d386330efa55f44d084bb29b61f542dd855b103a0cbc44243c38826116463c4241849208dc08e82b30fee09041d6c01d075a00b45298d8107863c540488ec6878702745dc43ad803a3d547a88d8106b3027478842b3846e092408e829f9eb600b41e14241846e092408e831f053d071e439887704920bc441a8237023a07ec0e38241075a0acc542424190ee09240fd82f1046e047423a801d048201c454088cd2b3a29dc6dd84d9005a3d42120c1fb046e047415941c7849207ec17682f1046e031408e8475003a18f4100835903ba2a4c5638abb158628444d29363030a28a415d806f048207444e981c71e22193c78f435985662a045458a91142226949b1818509d2289211bc249018a047420b84130dca08dc41a873d0e66083c22c82470d220bd41788b0916222bac53b886110ee21cc37f8b1516062c345988b070ef6284431989a5135a4d8c4b881850caa28c40fd820109d22ad211bc6e5018a0474046823708da299c1ed82f105da2a3c5558b7b0dfe149c5628b5316b60d6410087890d4218cc119865515ca25ca124c11d08260f741e9808d04910f4e1e9811d07ba105c209873d0e6611643488b091e7a3d1c33b8f4a87a70f4c08e808d08260f7412443d3818a0474209852d05be29441e98e1307ed14b6296869b023a11d420b801d08263d241ee845916223cec01686471b762c1c0388809182219a462f8ab50ebe2c241cd8695159e0d240c6452d823a00747a48f470e6e0b7c1ee8b111e7600b46dd852d01d636043fb8f428a5b46dc16e8327153113a61ec801d005e0dac96d83210802535c3cf810701a103ae0758f0e843b08741d6442596821cac55043f7971e466a1eec41311510f5601d942087932aa457c896b147d0f1620b866f254e19a21e1cf79077f0254768424187ae09021d6c41719a10d7678f8f8f1f2e3d6ca278eec864f0b2c162907c845b0b7c57540eb81263b02062c22d01d6031420b84130d760474588832706ba2cd429d85390a5a27a45af866d16490d7620a802506b90c9e0758b11082e104c35d8b5b018a047420a8025064e109c59a835d864a45fa193cb11082647cc34f86a30d8a2d7a192c33f069e09c2171caf1154225ac51b42e1983a0b842a4854316810b864ef868113cd08ee17089dd0476276a170c2e1047614dc58c42e19652150c58b425d85c20974594854f16650b864ef89e70a6a2772163c485082a11f420985210a4a03cc2f3426986ba23945a44265882a104c079852884bb14f429b8b40847714c429589de81d703142098455018a03ac12e811d04ca08ec20992d884cb03ac12e811d018a099411dcaeb102a08ec1b68c7e84cb36c42099657082636ac8e0425d823a0314075881506e608ea12bc4e919462c243548b58848311d400e8bc300dd08ee20b84130d76121c012847d04da09c411c928d0e5e36ec953874881d70234062824b082603ac439887710c22d845a38caf08aa097458a40eb84820234062841708261aec125811d047606c412b885b10be0b8c10d96d501d632b457c8aeb0d46318a075c1cb167a2d040758b0284af06c4125841315fa32bc0e58c63168e21c45b086a308b22c5211dc241018a104c12b84550475095e062841308aa0b8c046885b106a095a12ec6a309b2152c90a40eb88261a8c9a082ef154256f40758a9c84af0314125811d08ea007420982471b760e645758a99161a01c417783c312f213a432c4241818a0474012847d251a08e411686a70477104c1238b14845b0314b6a421b843607140e38af08437275c0e589de81d71a8c26c842723d1031608e80c5043603ac116808d106a1b0c4308b570d361b245b086cb162a21dc5a3854b09b21cf41ea8373080206c411d87f71ef108b606280eb04361b2c1b986c9023a08b4046886110ee1cf41ea8401048236ec1ea8401011a20d42428475003a105423e841300de4aac6c0816329ae076ca7e85e70ebe14342908e130a66095a120c01d1eb642246c08b8f0fee472a116c0eb011a1cf408e822c81d7031410d86cb0d861b2434d841708261aec08e8b5b16222d7c5a980eb106a1cdc43b8861168a2d8c2a59517134a)))) (q (q (ReplayFast.packedGroup 6 0x2cc86441c78b12432205bc01d005e035c42494f71646286c5618aa90b1202dc17790d6833b1df434e87ba8317005c0468bd111a903f63d587ad11a902b6056802f011a1214aa040ad802e02b426b8a01141e072c5e740ad811a005c0f39427090a007423e802f015a2cfc83995bd0ea6035c3cc8c970bc222b407e8ad915aa16f457440fd802e03f41c98af081fb005c1c980e995de16f457e40dd838e29a2058c08d101a204439981d8815b023400b81e7284e522c5008a0f016202b417a82ef05e627c44fc89f506f208e4381826f25ce0d4c3ae8810816327fc1f1819d07ce27e41328a2105de282c2de9370815b0234ade8753141628242958f40802f005c058802508fa175406e81d4802f037423a801d016201bc046801710de0ccc203401781ba11d400e80b100de023400b8401080e03a419c87fb137e087c5e7831f0485005e06e8017011a03f458c818b164e02b41fe8377076e20f4591418b816203f44fe801714120374046802510b253a420188bf298206540c5894681fb03f404680dd0162062c05641d98ff60d4416d41d588ea00742fc418b803a00bc5c240fd96860232074c341069a1002071c485005e1f7c3fe813309ad0376046886d05ca023403a827b01ba1e5c64b830505fe57e40718a91155a09d457440e381d202341db883d05ee023418282ff2bf2038a074c08d060a0bfcafc80e901f905e60468107882a0d1a074c08d082a0d1c06ec08d060a0bfcafc801715a629e413a8a9a81931d4c04640b18162023407480c901620aba064c86d0119031e0638797018902c6046886d076e07440ed81df002e02c43bc87970f2a1e3458c89db163a0b84591883d164e53dc8b68a9b14aa0bb411786ab06e102c6046886d076e09bc0ef8017192e02c40628b19164e20f417b8b22818b10542d4850c816309bc0468c9710da11f401281d10106076c0ef8017003a1054017816f2632203c37d96c9090a11f42f38031003a03342f48b13163228cc5938a79044a2a6c2e0830705d2031200bc08d0062037412580b10f324c7c2f4836b002e03240b7886d2632203c37d8d86819302c404685e908ea03244cc80e990da101a064c0250162023423e8b130cc9005e04680b1263e13ac23a801d08fa00bc03780d1002e041c0748316816305e406e84eb011a11d400e802f03b201bc4fe80d701620324474886d00ea13d41258031003a062a064c0b1003a13ac01781d901ae11d4037808d10da07f425640b1811a21b403a84eb02f207644fe8475003a01bc06e824b0062032427a80b103174c64110825513ea0a447fc40b181920074275802f03b2035c0bc89fd08ea01bc24280b103aa270a064c01d09d600bc0ec80d702f227f423a806f01ba0234012847d0192283c0c5808303222cfa064c08d003a13ac01781d901ae05e44fe847500de03740c5808d10da0edc012847d251a530417f80c90c0e17ca0ecc08d10da009423e81d904b2101a0ecc08d08ea00740e881d900e2360498c41d988fa009404180dd0496007404680311b760c1411082551d42271c75f418b849600c400e8dbb060a088412a8eda82f313ac0468485003a00bc437818b03be169c2d08237187a05e44c48404831713ac046801d005e062c98f81d901a20d2c00b418b88ea007403780dd09d6023401780d703c2062c12a829e831721bc11e818b060a36ea0f0c08d10de0dd40f0933c853f092c018801d044213ac01780d7053e27ec98889ca853f092c018801d044202c476d4255849600c400e8221082e09460ee879504931bec3384237811a21bc0ef85a70b4230f40be41d9a63e21bc00e802f29f64a0c0f080d081ef15244f5852f2b7a2cda071c2511551037611b80dd01c609bc0468c9721520c1c1b9883508ea0074012847d01ee4a344a481d90119038e04690a9060e20d4018801d0f2a1e648b680e3045207663818663056d038e183883506e642dc20140dd811a105c20a80dd14d21eb43ec858d01c6296c137872103b21ddc53089750f2a1e343cc89a514be2994525869d0a8253fa0ecc70d0fb21eb420b841504de53dc3908777149229843ca878d046a297ca868a6481c7023406e8a6907b608dc41a94e90b72163438687d90f5a105c20a885710c6288c52b80e304de0904a7b87210eee29945248a610f2a53bc11a8a5f059a250a06ec20f046e20d4046824914b6090453284eb003a00bc34d8255036207840ec81df139e034451189f10a920da405980dd263e2e9c5254255877a1cb20fec02508fa07f4946424180ea0e2c449824114bd092641a8075107a29941c5859f14be1b1c120c41914a108de046886d076d071e0e385c11445070e59d8b4115761df4134418585ea072c8a64127969e1a945a5411d839e020a062c07921010236062811d049208dc093808d08da299c17688271555049e12480c50826049c34d820f08b2091c17a82ed15d62a64439852718be2c22093c0c5024e061453082b3018a0924293847d004a4a345338237023a070a0c2c0c5024e299c11b8249023a061414f81c39b761fdc1d6418588fa0094041811d018a092411b812714ce06142f6829f041e00b439b82410386293c4308a69038e3d5ca6083591ea1071e2dc85bd04ca295a0e1ca67106a070c0e34241818a216c36382c714a20cd42138a56838f072c5338a6507c2) (q (ReplayFast.packedGroup 6 0x25c056808d082e104c137886510aa04440fe80c90d7602c405b80cd026205f40d8836307e2241c4d481130ea60b8406d4113818e034406dcb490f7a1dfc55b40cd802e0234242841508fa551c0f485e7018e099c08983a315862b1c55b8a29019a2ae205bc017011a121420a847d016e551c0f485e7018e099c1798112816f0bcc05b40b18362005c046879929d60db48ca80c503d2571410c9547015e04c40ef80db05e60bbc1a68767016229aa0efc1df15c62b7456f81f786c614640ce41df872230bc5458a7906c214644754131878e0f0457440db83620bcc1778a8b14f2274453594f504724f2c06d8352819307f408880e1076e02344328097036202b4018801d01921e64a7580c505c204c411286fb063e4674807809b239104c60468799076e2154432826f082e105496d81cf06820d543fd877702621f345458a4715222a0454281d9142103260fe808d082e00c400e822104a20322089ca8b152229e45128a7b019b0d8c08240c9815a03840fe80c9019a00c400e8221076e0234432802508fa077c3ef8ca90225077e056809718920b8479640cd812e02b400e802f019a03520e7c41704910336012847d039e044a062c0cd018907661e389a513624d8c484881d01bb0fc417a80dc825b11f420a84850bce099c1b180d10f7a26944d893631212071c0968bc5155904b61b183c70b7a04b440f8b1f0e222a6a0e3cbc5153904b62de8105103e28f43888a2682230234981801701c20edc0468417025a071c37d86690d861b0408883dd15d5071e00b80e1076e071c39e83c2838f03841db812d002e29cc04b80ad011a00c400e88b910222b2c3b38131044a08a413a94eb152e07a49e5823927120b62096c01714e60234018801d0f2a1e644008af5156608a40968b9f04060a747f940e1802e0234018801d106a038446a87d925f64c64a7b9331045204cc57a8a7315662a5c10182e905223fca099c133030b21240becac307462a2a099ca8107462aea070c08d2152023441a80e102664c6408840e1811a1e3441a8ded192e0e2c0704111802e0cac52740e1811a005c07e8835015a03845278af5038e040c55982011e4903863c68417082a37b43bb87df106a071c98c95d9188a0e8c05bcc3114e1025e0568017011a025c070883504de325c46a80b72492086a05bc08d106a005c1378c9711aa071c85481110d9a0e2c0be8133016e06120bec08d167604cc0be41c7a15200c400e93192a3505f689f82012bb22aea099c2ef05ea07dc5244111871602348548017006200740818ab303ae293c57a82270436080478640e1876e0384046826f10ca04cc0ec93031515038604b808d03160edc0e38e4b03b203849818a8081c302b404b818b076e071c725808d192e077c20b841503b207f40708a710fbe04443bb40e195220f1c0be80af06c6023424283810fae593c61894eb019a274453c94f529da03844d28a7b26c609942dc881c83fb4c0c04641e184ca2b520efc08d076e005c0ec930314e5076e2dc826501d107660ec8e491fc21fec153915083b30a1c71287fb053a26ea0c5c7b30315071e04680ad002e086c06387b301a253ac41a81c703962bb455981bd0efe28bcaa38acb02fa02bc13481fb056230d20e3c08d002e086ca758af1157606ec0e1ca372a8e02ce1c78ad8812f02b400b808d0ef21e5c3ca878d0f3202cc10d813301a2025c41a880102fa02bc0e381cb16762aec0e181fb04060aec54041c795ea2acc13481fb04060aec5394133802e2be40e58b40812f0edc059808d0f2e1e3400b821b01a204cc30591b9012e40d2099c01707de2bc2059c08d0f1a1e5c0598133038e075617080d1983a56f406841c7811a1e340598133002e0edc46a81c715e253dc55082ef2295071e1db808d0f321e5400b802508fa212457a8ab329ee4a3454b8ebd00f228bc66f870d0e422bdc34e823529fe5b74a864133802e0edc46a808d15f22d04a7b8aa905de453405bc603229502ce04687990f1a1e5c056801d005e05f406a80b701663074ade80d101c72d042958b3281a315044b340b7811a20043cc8795002e00c400e8ab301a208a453682f3173e3f82059d155011a05f440087990f1a1e5400b8031003a02dc57c8b4f016603441148a8b05e644fa068c801056d02de057808d100220d43ca8779002e09a40fd82bb01662a141d18af48167193c8b840ad802e023400e802f015a086c0f580b3106a02dc3bc87970f2a1e343cc942910020b8447489cb1412284c50d89fb016a4314865864f04d102de0688017015a086c0f58e4b011a325c0598835090a105c20a802f016e28044e58a2101c61fec3bb88b90f9a04cc77982c706c22884242847d0bc2282c29b80e10b7a239c8ab88fb183645d2071c48508fa1ec49d08e530b7a282a05bc0b3002e02b410d81eb1c9602340888417082a02da068c0b3002e02b410d81eb1c96023420b8415141e394405bc0e30eed02ce00b80ad043607ac725808d090a105c20a802f076e03f40598af1141e02dc0c587770fbe42a40998a5b1de60bd49bc40b7941e005c0f5801d005e50a447440b3876e005c05681eb0436023400e802f0166032406881c70f1a1e6405b88d4838f2104725808d0316325c3dc8a21164e14fc0e340b3802e02b40f5821b011a1d4c4eb8a01003a00bc0688aed0b12) (ReplayFast.packedGroup 6 0x53ac0668017043655b405a89df14b62b6459d82f501662eec52140b5811a007423a809700e201bc0568799016201e406388110f9a0c3c64b88b902620874a7580cd002e086cab680c501b60d8405a81d915a62c7452a832d0165036e4ea89cf05ea0d7c1f8890526c6233caf289cd0b7216f413289dc816b023400e8475012e01c403780ad0f3202c403c80c710221f341878c97117204c4a7580cd002e086cab6836103b253b406d82f501662f5405a8ae281b702340568475003a025c038956d174a2992059c361082a104c17a83f117aa241c48280af114a4d8cae287b90ff2579419f8c33166501e6058808d015a0c3c3cc8c9708ea007404b806f29d6033400b821b00e255b40628af100f2275c5768a4f15fa2b2c1b280b3138226a445294ed01fe2be405ac0af0f7102b600b80ad011a02d457e80c710aa203a05ac01d08ea025c038808d0e06205400b80ad00f22b2c5598af1011a203c41a80b3138226a41638aef01b62f1c57c40b38fae0f3440a88cf103a076c5174079802e2bc4046801d08ea025c037802508fa1f7caa393ff010628bc54b81bd00f23af40b1838c815b023400e8475012e01c403780ad15760d5c05880c7174a2d043c080b314b207543de89b112120e3c56c954727fe28dc55081bb178902ce056808d01662aea058c08d003a11d404b80e500e102b6046801d08ea025c03880e5011a0edc42a8097011a02b4058875f0f9a1f7c09880cd01b62df432980b5134a4d8c080838f158e207446785b90b7a28a41328ab882032ba440e85b90b8216f40f08a2c81b7023400e8475012e2e9403840cd858e1d4c11d40b58f7a2d243e0877d0d360f1455f40b1815a031c046801d08ea025c0378a5910221de43c680b116fa0b840e580b527fe04c41f8890713521ef432940b596fa033405a8906819b0fc45e283c7155902d65be89a9114a1ef45918ac313ce02d408040b1882e104c17782f50162149c35d8a488163031c046801d08ea025c038806f05ca02b452c88110ef21e3417782f5019a02c43a4870d012a2df4170802f01aa042c0e5848708fa1cbc9ff813101b6194c3de89a526c6044434e8b5d10362b7a088cb5710362b7206dc0db02222b4c1c78ab681b7476c2f880da822300b464740db804a45648ef94c1211902c626c82e505c2007401780d5012e023434d83ad0be202c436589d915fe072455a40b181622922066c0ad018e11d400e809700de023452c88110f1a0b847b840b194d2299452a93ff14de2932056c0c7016202b2063c08d003a11d466b80968163023400e8475012e01c40378ba50162120c3ef81310ede1d9c0e58363022626944d8936312122f141f882f501b502c6046801d08ea025c0388ba50fbe04c43e6841515c62ac40588ae9169226949b1881d0b7216f41338ad4815b023400e8475012e01c40378017004a11f4408810b0f1a02b4561838f15c6551c9ff80830792058c95a40ad811a1e343bc87650eba11d400e809700de031c0e5836303aa1ef44d289b126c624245e280ad02620fc417a8111019a2b4a088c7650eba036e1c78a4b158e2a4c467884b14510336242847d152a293456e8ae90b62212c5678a2d0bce136420c85c1239902b61b181cb011a11d400e809700de031c0ea87bd136224245e284170826551c9ff812d144e1aec92682f51491025e04b808d082e104c05680db0f2a1e3408883b70e761d0c42a80cc8223092c00b808d106a2354a7b93190611036e056826f012e023464b811101b6005c1db87c311a90446137808d192e105c209873b0e821d0c4328669019b1a4406681af024d033620984170e761d0c3488111019a08cc22c8247161104461258031003a27bc11281ff1e6503363a18741106a0b9400b841307a206c41e18459048e08fc58a81fb0b0502b61378097002e02340568c9701c2293c36680cc81c309bc0468c97002e105c012847d08260bf485486bb251a23541db87410e8619a4245841308b2091c12b8b1507322a649a390610e22411a056c097002e023420b8031003a104c3ca878d0f3202b457a8a4f15660c0c35d8a7304522bdc1018c771e661d0c06dc73f101d02b6046878d012e02b449d80cd876e1d0c10740ad815a02343cc878d012e0c0c0668185076d0336018809706060bf423e8025251a02343ca8799003a08a43a087430d5903261d18a70815b005c0468af1015a032410d81c1141e551ca758ad91576005c1c78af08193005c5788097011a032455d80b70ef21e5c3ca878d16762d040ea80db14b6080406640db86060e8c54040cd96820b9435583a3084a0be454040b7802e2bc4137808d082e105464b8b47078e02dc3bb80b38fbe02ca064c26f012e005c0468799192e03243a0873f076e266c46a40c9811a1e6400b8af1012e203c1378c97168e0f1c1728417082620d439d874310ca19a43488b41167607dc59e40b795e20b9420b87af0f5603f459e8b41076e0d8c3a0874307e219a44838b3b13520672056c017012e0234012847d010602b405b93ff05c502de04687df002e2bc451b847d004a020c018801d03ce07a4a758abb07462a0418182f926321c0c085822715421d0c4bf8b3a815b00bc2428135015a135cb278a0e815b2b6400b8af1011a079c05681e881630b1c3a98ad50a562b4a056d4eb071e2aea04bc0e1076e))) (q (ReplayFast.packedGroup 6 0x1e9417a81c5004a2c0458385310161009603c821700e9007604b801700f201d41db82df01660074422883f016a2c8a00ec09705be01e423a801d011a00ac05685a700de09bc0188025005e215ca7b8699192e303c3cc88fd01ae030c5188a99049e046456740c380561a6404694f710ae025c03c8075018a02ce16f826f00f201d40468795192e085c05940ad85be01e403a80ad042e2c32056c09705be005c03c8075076e20fc0618845164e03dc05640c3802e0d8c04b82df04de01e4015808d0fb2215ca7b8699192e53cc99880c30d36189c2dc80c7012e01e403a80c5882617343a7809700f21b9c03a40c38186092c06282df00f202343ec933104de325c01594f310ae095c3138097002e0d8c2dc8c5b018f2bfc58090a51461030e0628079011a1f64998826f192e0b7c47086cf1662030c79940c5811a105c2098721264e1c1a061c07900ea025c04687d9266202dc1378c9711c200743cc802b0d3211d401781dd03121c0c0378c0f01ae2ebc15a80c3042e41849e840b7812e01e403a821715fd02ce00b807901660eda056c26f011a1e5464b8079071602b205acb0d08322d3a056c0ad162902ce586883f162902b60468795015a1ad4361826f192e005c5b08a6916ba1dfc17a8233086102c620c8787159e2c0418684df0ff22284453888511a218fc3228252815f276420c89e2802f005c04680af0f2e2bb403c80750f2a2bd420c822c815f104c22b80b3002e01e40158075011a2bac0578a4f0d8602c2057c01701662bac05a8af700f200ac0da8af9011a092c1b386cf039e07ec5da88d3136210cc05740b5802e01e40158075011a1ad4058c0b115e902ceb6a8017015a2bd403c80750056023457580b1883202be0838aec815b023420b8b0a812f05e40154079811a21ac015c017011a025c01583b710ca2be400b809700560edc04680790ffa200c5788485082e105423e826f10aa1ddc3d893a115de03a4062402b8056005c04b808d106a01d413780ad11aa2be43ec8c9729ee4bfc3cb8799152e2bd457681d51566106457580af0162293c35582010d1102c604b8017106a01d4046826f015a235464b879715da105c3ec92ff15ea1064575879915662be40ea94f7152e00ac20986bb0d962bdc63b823529fe26944ba950d0e1a1d12057caf515f2105c20982e505da293c35d86cb15ee1d1c63b8633046a1c345d594fe815b02343c68017012e062c57c8835005601e40468475003a00bc40587df03ae086c056806f1402531c0f58e9f028e3bca056c017012e02348548a4f03ae275c00e802b0cae2bd403c8031005e16a40818aed1566089c06a92f6805701e400b808d090e11d420b802b08fa20141db80fd04de254a04bc079002e0234243848508ea105c00e8415005611f404b883501fa0fb43b98953015a01bc2d78797192e1ddc46a87df28120ebc05882b6815b00ac20b848700f2005c04b80fd08fa11d404683ed0ee6254c00e80ad1b0205ac1f78ef3256a0e0c56c884110922ba44298ae2815b00ac20b848700f2005c04b80fd08fa11d404683ed0ee6254c41a8031003a02b405780b30e9623543ec92ff2bd102ce03c808d006200748548657044e1ee40b789be815f02b40158417090e01e400b809701fa11f423a808d07da1dcc4a98835082a0aec0578133186a1e344298777188a1f7c06440ad8056105c2438079002e025c07e847d08ea02341f6877312a620d405680af01622354059830302fa30d4a23884915b102ce04694f7002e5582058c02b082e121c03c8017012e03f423e8475011a0fbc1f6877312a610543c688530eee31143ef838f0d7a02da057d5d90e9502b60158417090e01e400b809701fa11f423a808d07da1dcc4a988350062007405688e1192e1e8446a40ad8056105c2438079002e025c07e847d08ea02341f6877312a620d4018801d04960c0c85480e10e961e54114409780f2023420b8415076e200c3fe809704de325c3bb80ad0b5202bc242847d27421eac3d8857b016202d41d28ab9158602cc062c5351d1902d650d89fb1442282c1b187810b7a14d410640b3958e16f455c40b195760e9450740af8382072c50740ad80f227f41db80ad012e02343d887ab0f5a02bc0588abb16322d1c5948b4106ae04140e140b1876e1eb43d587b1015a025c03c857b011a072c0588363022626bc4d889651212185c30e84d901662cdc0e38b01078e16c406e40b383962f142de85bf155a2c5452285b12a8e29a409882f507e102c6242847d27421eb43d5834d0f6200bc5b08b330ca616f4aa394a32a76394a057c7ab0f6203440718c1c815b02b405787b10f56264c056848508fa4e8400e802f012e035400b821b00f2023440284751c9e38f47468e911cde07a4a8094d5093a05fc7168e43054e4942057c08d00f21ff440189a6815b025c03c808d1006007420a802f0b522f6a04bc08d00f21ff44018017082e105418787770f620d043d595c5012e086c12e80ad0b5207ac72740ad8f561ec412e89fd02de393a04bc48508ea53ac9954079802e023423a801d012e01bc03880ad061e1e64a7580c52ada325c10d80cd016201e406388b9026202cc5a389eb164e29a41b082f507e22f5448380af13521ee4a768b60816701e4056830f011a1e6464b801d08ea025c038806f0162031c45c8131043a) (q (ReplayFast.packedGroup 6 0x1cc421187351b7612ac955824705be3b1c39a87311b7612ac9558423048e0b7c157845904da1b9479582e11dc60a2c171815d1782058c02742df971e082e24982df04163b3a16fc493012a3d1c79282df1db90bc601d81a885830b0460542ef894e08f60b2823c85bf192c18c828b2b9108a6208801281c7192c24f83d4809f1044211804f01c60254114849505be112417782f122161c5488842efa1a642ec8668383198a4fe216fd0d926820bc488c4229a1ae08a401f919e81c7104418282df01c646cc86a9113088a0bba071c41105be126c07184451ff6443c17790d081c73ccc87a80e322550c168c591af21e2038c8934303892a1fccacf94e085ff026c75242fd81360a4401d82651dee0bd617a806885f7306c75c4185830a4bea176ce991d763afcb1c8eb9093207bc01c806924c60bb217bc21f179e26fc04e8ea885eb13ec44340dd82ba0372179cedd01363a6a178c013045a306c8bb40cf852e0c6401e80ce85df306c009918a853f0514071c28301c5034614f80d11d7e00f475c40d194563afc0688eb885db0e0ca6f8cca841f129c2b681b4802700f40f783830516083c050801284534454114822c85d33cfc0488f1485bf437c8c0803d05bd0b8e52991ae85c312ac95593b702e236041408019006a3b8c11e8f2b06323cfc0678efc85bf472c8c090df22c2446a15fc94d00060afa16cc4a706521e7c40385b4859b129c0da856b071a3bf4398838304da0abc12382c788b2325215dc16b094e01ca15bc79b2a32142a15acf71094e108c36c8061036a21440be85690ad63bf47ba85210a260e341c18d44850f129c0da82870aae15b4b358efc816b064405a41cd89da13dc0e642b3850e2562019c063014e00ca157cf771e7e093479542a79eee081e79f8f511ee6081c795429f852e3afa13dc1b5002e2f8a13ac2d3143109a62ab940084cf057c773426588a6052455e41bb83762eca12ec503283d09669d894590342063212bc4ef0c8e106a12ac14307064a22128c5772801093e2ae92c28497124c24a901083ff1b740ff42498db65b0a121c6d72cf9090657985210ad216b211fcd81003212a411ec56d278508ee0b193cc846f181c2f88f4d13563d1211ac1711dee50bc7834233828655e2117c28b1e6d08b68de92a722f908a6050838303de083c009c01308de5642112c03d041d087679386491eb5086e30480da843313ec49642179f1e1cd47c8420f828602840f7838310f622c4944420d899e52e2052c5c90149082e7608ffb1d7d080e7a18ffb1e5d0806761871f1d7d07fe2b8816083fb1c7c79b40c5829603120fbc4411d8507ae45788d729c90786a53925483bf028c01641dd858a23e20edcf8701463b220ecc4a900be159c266816083af1be430641d58fee4eca0e7c2c52921072e76880a31f45072676d8f31299e3bd20e3c31909e203e404b41c5889e4fda0e1c03b0259036e06d8f1282271b5414a8499007213740898981131623cc44885812b9504ce0278132802f005c37041c1802e2aba0dec0170b4503b600b80ec8377005c92541b5802e49ea0d7c01724e506b600b85ce833b005c72a418b802e56ba0c4c0172825061600b87da82fb005ca734179802e49d20b0c017091d04c600b820a8067005c01940db81b604c47888d7901363c3a0a0c2bd035104d6148962882670b2c36b8b9282430a2c99a40db81b6048478f83170e6a02da098c0db1d3d04b6277895b01c9049e3258cc282432f3c06dc0db1e25044e24b925a819b1b5414580cc82234cd49ec94e281b7044408980da82332364a6f92888227013c2088f110882046425489991e1a044c38f8f1e822712a44cc8f0d1c6e3b6478882ad00e605ac779803f0a8e044a08ccf190882104425b81191e3e1fdc24982930e3e1b54b4c8f0d1de64f340b38ed9007e4fd450689151e3a4e1439c94e31e41046622092a728f23c340218ed927ea245446e828b266a044e39a8f2081b7036c75e411181b6041a085c4291791041e75e80951e1d0416220938a8207518c05f410189ea164207fc55d0b1d03f62ae800f2a4d036e06d80b71e2649542088015009251e478f80fd1e3212a471b948d133201c476c8ef31e1a0a041c180a103de00f46f840fd81b602dc92a801528f23c7c84d8f130daa125c25884112d323bcc0d18f1b1656260430f40db81b63c3c7898f11092600b422092a71e1a3fec3988f1c81ef1fa41c640f18ab217c42c940e9801e5a6206dc0db0dca039e0168f1081cb125423240e3807a0c6409040e189de180424640dd8ab217c44b440dba2c63c3c6f18f211bbe3c4c78f8f1108224a9c2498f0d23ca0a0c02084e10aba3c6471b8ed901a30c64067c143024103364648c168193254444c8096818f15642f8848c818b1b5c2ae83830852183a061c28b182d03062b394d2817b1fdc24b86f108be4f1205bc41f1e4102d60b08a8281671fbc5f840b1828a226a057c13d0a3902b600b80a70086515c0978df5035a2e5407380f128520c8c06740978182000c05e408d894e050203cc0170fc61f844174075811e41ea018d5851e3d00be04a8ec4805715648f240259ed611047bc401da9364a9417d4017882e1054209808d005601e403a826f002e025c00e87ab11261e3443390a9071649bc3bb8c97016e0cfc1aa87cd0fbe211412080af0a4a) (ReplayFast.packedGroup 6 0x266c94e801a861b2ddc9ef8cf4860f00fc01d8e9a847329f4192827124ae08e4397426b805e4a9c13541858e061c040c2801a85eb0bd46a58d29074234da17acc2518060e6c5fc40a587ce01e203fc07f014a25641da83a91af90b1e01d935284d71cd46dd84c700ae0bd4946424b9e9a09ac125429f853e54946b3429f853e0e9c1cd8d3e853f34b41ca8d3284f302149f340a584f20294821427982be051c89e424d849a40a40ae8fc4849b057c0ac90f0849740cc8ea84a505e23bf2105c4990495081e7438eb6814b052c7ee405b80b633242ec8d35072e350203fcc2517b20eac609406b80d601fc69d83a31b0501fe1d883ab1a6501ae6638d05074e336a02dc3e91a623322017c02f009e3d84398802f00fe029439a82af04da1b6480d805f033a12aca188efd1eea3cfc0358ec7030e03dc9ee8c530586322c9a783e30f92016a035c02f1e5601fc05287351e7e0a5c36c901b1dfa0abc136805f033a12aca1880f727ba32040358bbf027a050c78a8f831dc501ae0b88057098e017c035808501060b3407680f30d1607e2052c731014907ae3258286814b00bc39a8f771ea21a14103402f8e6207ac0278f2903d6013c39a826d1ed23cf4126802f03d6013c052807f0956083c0da8efb01ee091c1c182c683d71cc4105873503d61afc79241eb84163ccc03f80a50e6a1b6480d805f098e067402b8f311dea3c9414283831c6e020c76d817f1e4e050c249844f03d61ccc4978c011e71082e03f80a50db2406c13c820b012a38dc068420b80fe029439a82791e8e0a7c2278e3704150a7e39a8f3a84f31cd402f84ab2862155c36c901b098e015c14f8e37251a0af413c830d089e0c1a186ce37061909e677b8edd070607bc1458143130609e214fcf051e8e38dc0678eea814b013c14f80a51e510ce63f4818c853f013c052829f1d8a025439a8f3c853f01fc39a80a5009e3d9479e809d01b63e0c7408ee1053e3bea199cf591e0a306c77540a58e6a01fc25583390666041c95583471e863bdc7a080a51db90cce398833286973d0c0ae8edc868f0254068433386721cd403f84ab171e525c1058333089e0254767410781d60274083433980fe017c2559431098e015c4db84e52de6556a19ac15702ba3b62199cf3b089e3d1a17ac72309f90b7e0ae822c824f1824b7140f1892a03c203fc2df1e5601fc16f804f1ec101fe398807f05be3d4203fc2df1d5201fc16f8f770c9624fc77e849f0542051c34283d480ff0b7c75482df1eee3dcc2ff828d0d0a049a004c123001201fa16fc04f05ea3ca475082df1d42566c0c942f585ea0caa197c1411df10bd6197803909320bd4acd809b137e26dc9fe8191057a06a477b43318a22171a197c32f0e623ac2197c2f50656015c92a8ea30aca3a9217ac2f50e6a013c17ec09b1e790bd60278ea685d34b1475342cd92da020a160c09b23310a1e24d8286856b18e421e42a79b56595c8e240e1889a0382143d29911820402132c14b0aba13bc328407580ea4fbc8d2407580ea3ec404a900280eb026c03a40a581420b02027c04f014a4a9c39a82f6814b0294398842304ca1cd4143820f05990a1e2118247054d09960528061009e1cc421184b101b6027439a8f251e8e112479d849327f22434951925f126209947a1820f033a3bdcb788f4484cb124c30484da814b013c052873503330ba476340a58846036c04e873501d5013e3988423009e4a9c052832f0e6a066412384591d520ad412acf511dc63cfc24f82868333095419784cf009e4a9c39a84e7010a541c17093e7067e02943988423048e04d40cc84a51ea23dcc1488efd04ca00ec17a4135826a3d42179c29117b104d67b981351dc50956052804f254e3aa2052c731065e018439a80a5013612647a3844904aa083c399819d1dee3d3479d8f4500763004497888905224e4a12ac731014a013c197873501363d1c22484cf0dca01440429507254e0b8410ccf3b01363d0c24c93e7067e0a4417e962903320bca052c32f099e1b9402880852a0e013c953873505c24f9c19f80610e62108c75882190892129c1078733033a06d422c8ea50aae15a4249852904aa0bcc923816f1d5602942cc8b390a65095675b8e9d04aa3aba10cc731009e4a9c197873505c2108c12392a70e6a092c26786e500a20214a8393e7067e12c419881990e663ab475b8ea31d3a0a1410c94e086634a9c39a8ea5049612c417987331d5a561c75b432f809e0cb6953832b8e6a36ea191c2b11d550c3e0a382912a210afe9ba8c0084ab300449788af04a90ac62ae84ef0c02038415f8590845b13d401f848c84070a34071404f8e6a013ca838731084609b4123845905623a047c1929104060abc64a86610706443c89590bf0c960c64652941b1925080e1168f831d020c347998ef51db63c9c1c181431836124c601817104050c3614b81ef060e124c93b8eeb019e3c12183cedf060b033c77c422d9f063a043728305219a45dc885814318360e0c116817118050c167c1828b03de3cec2498f470c9649e418c8edc85631cc42118459048e09b41588305055e320c148828520090c16183809b1d423ac41828ea4860f0ac4183820f25223a8c14896b31ded0c1e75184991e763d1c7928f430522049a182c4931ff50b8e46e871285c338146f7809b1b950b7e04d8f24809f))))) (q (q (q (ReplayFast.packedGroup 6 0x756a06892e83a7214477b41d19f063c240678eee838b026c75a41c38dae51ec4cb8716837b113c15f8088836f130c0f786d705960a2c9ad41b58eaa0c320d7cdcb011e374a0d6c4a50bfe082c806418586724a440318160802f1cc400b4101893604020bdc15904cd04e62508256826b058c11f412d888e12f2095c44d0385049625081d481d31284074411d89425a62088c28f0221043e226812c816300fc05840d5a2ce0d1a065c49f058d0296250824e8113124c0e2402f868a00ba041c65f049101fe14184e080f309bc37b4075851604e2035c40f0a89013e14786f2805f0d3c08740178e66005a00dc2e91ec1005e01792a70dca013c13584f900d6005c2cf873501061bec381824708b24a847b48ced19d21aac6414017805e4a9c04486e5009e09ac27c806b002e067439a808308aa01e43818a74802f1cd404484cb00fe1b94027826b09f201ac01786d9048e116403a8061002e3da4381870103fe05842b7801b064a29f405280cb0eee5b0c34692011a0e542494640cb8e061d8435d808319d233b434e8cea814b0d041a8827080371164598881905ee4804a56401793364bac3c6801b101a1c2400b4089805e4a9c372804f04d613e403587030e6a1b94027826b09f201ac044811d01064bac123845914fa33b466c94e9107e33c2044c02f254e00bc19584cf00c201fc372804f04d613e403587030036266c39a86d90106061408e81bd048e11646738ced1092336203fc6e5009e09ac27c86fb00d71ccc03f806b04d600bc02786d911e2116c04481af0e6a02942ee92a1080e06dcb028dba814b022403580cb01490226017826b08b601fc478806b009e12ac37e81250e6a1c1417b87350336022406a412589560caa065c26b005e013c065407f8e6609ac22d802f0db204942ee873505ee1cd40958a7d005e1b64092806b014a01840ce84cb026a1c1410981ad02f601fa0d6c017035e0e240da819b00c20674265826b009e1b643d68727035a176c5d9837b06f214cc14f91f123ee181c8f1413580d6066c39a8a7d09961b64b04945b026a097c1b68727176504d60179509298104ae39a802f0db204942ee82f700d6029409281350e0a06bc01786d90bba09ac027812b133658140dbc2bd24022cc480f8b89238a0bc4892412b814a01ac092812b005d04d639a802f0db21774265826b009e006c40c899b251a48043938b31203e482c15991a88263066cb00412ba88a5302092c02f00d60294135804f0dfa032e6fe827a814b0cb4017406b8e6601aa041c2850522400a03cc2a72cae4702035c73500d6129c05280830e4a09ac0278075259a0bdca8380788107013c135806b0e6a091c22c80a5094e020c7b4811d019601d426781b505c20bdc7539465024a05bc2ce82552c8a0d22092c6d9005e129c385820f036a03dc17a8213063a58e465d40cb809e09ac39a806b014a020c08e899b0196101c1bb84032a0e36ea065c4a70db21c2c017826b08b2091c0278075259a133c0da812b05ea05ec2b4859d288a032c946411da3de409404d8f4c81971eac22c824724025b0c14f8189036e20e44208d7c814b4a9c0174083805e09ac0358735009e01d4333865f094e06d46fe89c480d709ac22d81f5005e1b6405285dd0e6a09ac027806b01060f6c205876b01960a041808cb118b20b5c90540cb805e1b642ee826b009e032c03a408380d607d401786d9014a177413582470e6a013c03a80d5099e14241808b7b080e04aca22808303a20bd206ac6d92bf603541b9836b003503562848239081209e43d78b311cf502261ed87ad099e1c9c0448bb306e62062035c02f0db202942ee873500d636ec03084cf01960bdca83870500f1032e04284cf0e4e4a34a84933f103101ae01781f50db202942ee826b048e1cd4027806b00fe01d417082f71d4e133c042950728ca0c74092407f805e0a0436c85dd04d6091c027807505c20bdc26780850256541ca3282f5026e01fc10a92af01960084753811d09d60354092c1350136086208ec4a5058e0b048e040cb85ee4b34098928d0106049415e81d30196092a03fd445023a0dfa035c04f04d61cd40178247014a07d436c85dd2bf601ac12f881900ea0b8417b808328ca064403f42d7a03e47ec90192252389097e1b6823880d7189c12f806a83eb09ac22d899b005e1b6405285dd04d61cd402781f500ea133c042937f288a31ea0fac02f13361b6405285dd04d61cd402781f506ee4a84201944507b244e403a41f5805e266c36c80a50bba09ac1238735009e01d417b84cf068e05ec095944501060bd40e9829f27223d820bdc37b047104ae38281b50fd204ac0c68a7d288a44e2052c02f254e0292065c0cb06924d5c6bd40a58e6a00bc333865f0dfa1bfc05282d7005e09ac12384590cce197c02786d900ea0b8417b84cf036a142404282792b4615e4a01837305ea07440bd81f5008e169216bc73504d6013c36c807505c206d4a0182d6814b1bf439a834d0e4a1c9c6dd8061014a40821a6c6ff0dfa013c1358735005e0d3412384590cce197c36c807505c20bdc26781b52a0e500c13c82d700b601fe03f831d02f50d266cc8d97106e365216bc4cf25e61fa41c4834905ae34ba1a6c02f254e1cd437f86fd005e199c3d5826b0cbe013c03a81b5280603dc4cd87c500b509ae398826a868f) (q (ReplayFast.packedGroup 6 0x4d41408f271df2050c05093350222236c3f688b326ee2a7c7ab4275800e3d54752849907163d3c20884b10132023c7888ec3071e091c1c68017296209d47ad8f571df21b542af94b70bee3d4a1c6cf4f071e3d640478ec301323c4424c8f5d0dae0e347ab844b1ea50e3e0478ec301323c44258841109321ce47ae873f1eb61b4c14a838d1eae0e3c76f85171d0a3be21c7c49910a2252c77c438d89620c4471c96052982261440a8511057a012438b891f2ac50e2e3b9838b2b364d321c5cea507164d341c68b8a82eb13f422e81752ab50e364b7833e87171c747ae934d0992015c0a686d31e221d0c6ce896f1ebe3be47ab855f050f17f41434389a56e10e2099c1331d3104b674c8eab025a3aba1bfc08f1da10da61bb8f0103220dc40bd836886ef0ddcb28437b9e32024c765437989663e6213dce9906ca3ad20c4c27b1f1505e66958d8082eb129c26480610ace146c0b086db0e5227240d185d3031205e412e8174867f1174705843b2ab60cfc19e940a86ef498c5b54081832202020c4c5670a36174c0c488070b590dd60ca953e800f001c79d4373a54e08747924109827e1574149810886a7055c0a58ef28607036c04c82d3099e408400b830306c6068c1524303802e3acc24a9670817b1ce416984cf20420644a58801709620a9405e857b13e658c414883530be21cec0fa84b11f3a0c0c7d240bd8af627cc7818f071e0a0a4436a85f1089202f2152ce9d03ea3aca01cc039054a572a1abc3571f450c0e224830286e30644a00932f01690db6b0282d102610dae00b8f6b213652c40c8962b03ea3bea0a4c495001f05242ae800e86d30a44a16926301010d9e0fa8f0482673ac433b844902650d96759814d1d3d0d86783855d06c10d8e75780991e350d862bd8eb31e0e27cc007c6d705220e0c007922a86bf07d4779435783ea3c221a8c09306a23c32074cf8501d23bfa1aac92f26d624b4b7392931e0d0d4e7cb80e91e050c767748ed92ae63bb2159c6090d6509a62f8938e824b4d440924185831a1f9c0c241318336527401081a5099a15cc44694cb288e1db409840818dae4e9cac982bd0702020481080212cc1049625985f12b2d0426134812481930544064835a800f12540038109096a0acc1a98e811df20d54740831c86a7001c08482b3096a12541a98ef903ea0d567ad92a7043a3c9a1a9cec30476058c793942f1eb60d463fb8110856712d424a8f110566028c7a786d7136e05fc1a88ef9027e4a3c4a683551eb651e4021835286ab028c7a789b702fe125425a86d71df23c4409f928f129a182405243539dbe302c7a943518566028c7a793fd057a015c36b8f110c1212d424a857b2c1e3d5c2ac83511eb60ab49538f2703de0a2c9ad8a7f0e8218b21a8c6d705260fca10ec55d0dae2dac14588dd001e23d20bbc2ad095651e4039804302ed042600381091eba3b0c00b84b71eb6087418ec1f51df1087600381091eba0acc00b8f5b092a08ec3fb831d043a1ce47ac431d84763c9c066804f1dbe0e04955847728ad0ace76182a181263c42134c38312ad07d614980e8823b0a4c25b80e882133d7400b909b2b363d6c7a78411096204747ab81a30211047600b8f5b2b363d3c20884b102263c4436a849526d1044e7408109823a3be2003cea5000e3c9c9a5803902123d740af8495285a223c46e82a11bca02649fe8f111e9e5814208847b1ead04269a58b8b002e566c39c94b11eb63d3c7ac82472c56104408940078ee63a9404c808f1e2237dc761829103ea3b7c02382b31eba001c7ad82ab0e7e3d64084824708b23d3c1399260800f12d4148849519ca03a430f80071df2260413494988567005cacd909b29623d6c0c8962b056507d61488495006e4bbc0fa88871e9e246420884b1063a3d7467294691eb63d5c39f94c11eb20124564431d802e426ca588f5b032258c4a4c41098556132470593eb07f20984084831d27a50a1e40b87188373028401f855d027e0a1c94c929b03724afa03ec7f70936193ca4d807d122a11bcb33407d893601f4a4d433985360ce21a7c7f70c020cc2004c55f030e0022174c4b305d10d3673b95eb18010c8619495d906420dac3af8832869311844c14347889a13bc5f34345a70a187a1a0d26325dd084e40b821286730a2481740bb81761d6a198c497017a117c237959f09b50cbe25b84b31f6d0cb616e8bea8177153405d40fd8dae0b1407e9566865700fc087422d8be21564220822c864b103c24d91e4861b0284ab343018936031217ec447085610442db42e9896e427211fc40f047d0b7e2f8855905bd04e6228813885c33cec2268f4085af38dc163ceb920ca3b22160c0bf2cfe0eea15fce81053a0ace0748ef8854f10fc7d6429f898e5ba2147c44311824fd2138c2bd04e10a0e36a94c484f717dc2f88f7e81e33eb48fc80f0845708ac0744279829e2d9a138c6d528dd09ae07c8f7084cf13bc30094af02ba551212fc09b1d5d095e17e8ea6838b07147a5425580ba4f9a127ceb5011e3b4a125c08f05d909261488c42847f00ec23d42399e42024c76942198992015c40b84b30bfa24b410585cb124e0af433a89c92a9610f210acf031dd2033c7984213858a070a107d5511299082e26480570bfa12fc40b8935125a172c4ca89270cea39dc21e846f066107d66ce832f27f9) (ReplayFast.packedGroup 6 0xad67808ee718e23cba070d479006a50bc0b192a7026e3e0c00b963101c20a840a4419f81d601b4a3c8015298200d4a178163026e4a9c7c180170362001c207819f1f223c047658ee71e5e028418c82cb002607bc1459575009a012c44b88c3121a02e410294af01124b920cfd42f02c64a9c00b819f05431134249921b1dfe3cb425a821c833f51e401a942f02c604dc7c1819e84eb124c25a827514ba562449692931dad09d6785821d1e71090677d8c1b1dc1067e00b8741029203842ae8ed71e16562478441499dfe306c77240eb800e01b40758149271a03ac2268f7f033e03aa11bc08f045b1cfc767414182824ff20cfc44d002e067c90d4149800e01b4075938d000e01b407590b9025725bc70940eb829203ac0958ead1d5e005c75a817b881e1b5c2db40eb829203ac6ce8371060e05ec7568eaf1d363a9c0ae822c82f70644af68d9d002e124c0bd8f911eca0da41488f2f0e7e0aac7c684590d2e49820bdc37102f6005c11b80c79f32060c0634237833e074e27780cb8522032a0a4c0eb002e2c1409a824f02563ab474d93f5254624c439f80dd0cb63aaa095c08f1d96005c09540eb829203ac00b89f303a63e447c58f01247e08662af81e587060a4436b810a8257023c095824e83a703ac4f9801703a63e6414892250e823e9a0e9c03b2c6203840cfc03b081e11ec7c040eb81d605267568e9d0296124c19140eb892600ec4f980eb1e022fb40a0960481d700ec00b80eb1e1215740708f8681d7023c075812b896a04ac76440eb896a124c4b780eb0e8205243038a5d0fe624bc95d894f23da3bfa0a4c00f1e1503ae25a81491df503768308eb080db001c0f280eb03ca3c3c0e9806d01ba3bdc0b5856d0952001c249801728660aec7a58f25050238dc36b81ef1dba0b640a78319291a082c00c8015020e531c097859b2c1e3f7c1c09447033e3d1431b84c904fe2ffc5fd8f3d11be170c30741e583a601b406e8ef701eb12a471b948d003208f206ec06d03a6001c06e8f0f1c6e3b744908f4081d700b407540dd85c2001c0e9806d276e38dc76e84a902e22a247928d81006a03740168ec11e92050c05082810ee6388c93e8f4b121a030492f8a9f1e89037618c8143014201b40e980171e9631c45b58f4511b251b444c831280db001c0368f4501ba3d247a182eb1e8101b6170800701ba00b40758f4303a603d477b857302c62c140ca8edd025e4fd400c8915122601b49c2927f05023d0c0038edd09ea037401680eb1e92124c1a587f729c6165c11b8f4a81eb3d0c2ae800701ba00b476084b71e92124c207969681bb3d0c0e980070926103c00b92a71e963c9407a8f450ab203740db8ec081bb01dc17081e51dba03d47a2800703a64a9c79280411e860374a278f0e83cb005c7a584b503a612ac7a180070926525c0f240f5802e3d2c0e992a71e4a12ac10c80eb25560d2c76e831905c203d20f2c3731ded03d67a1800709ea074c2499589183610747a68ef701ea188c0f2421983a6089c10c8ef6844f12ac02f84cd03fe068c44694612041086600b8f4b096a3d0c0e9800709260dca0e9c2f7000e0c7c1708017044e36ec1228f451e96001c24982411e9a300449682191e7a3d040038493061610ac76e84b903a5090600b82271b76091425388050c4a09d479e8f451e82115c2fb85130482363a13ac017044e36ec1228f45094e189440295d11dee157c75189b702fe129c31288052ba23bdc0038f4126ba3b740b792e10e7a139449e4245a9820c44b02805527b5089e7a180171e9612d40038ea302563d0207bc017100a1894970847f01ee1754946832105b6091417a873d09fa11620ebc43d0d7210e20b9c17303ae5342056c04300be059ca4b806d08ee02b206ec4ab25560374740908105be413a06ec2272176037488b4227802e089c95384930162436c10e90cc844f12d425991be841712a4aa141d9a7fa07640d5c73f041503ce19f845d035603ccaad420b8e5213f20f3d59b067d07061058c0081df0e0c149846681af06942668567296238e40cd896f06221884a2d960529821494af682d1002a008c3b1876d0ee24f9c12d882d2ad20dbc11387430cd101662b38e39033625bc310945b02de58140d294c101de079c811801500b2035a060c4a902e24ddca3686210ace017c26593a1038203041be42558abe54b2104c4b506bd03b69fe82cf0992015cb1f805f008603b4104961282131b540844229a79a0aa412d873b04421744184420980ae010c0b380a70d6200cc0fcd45503f103b602b84c9136e0b3407982b501d9078ea6080152c0a0b440cd84cd255605b423b81e328b609520bec45d1b3d04d66ce836c800f001c79d411187660822060c4a900be05f436f84c702e251b43109377079e070428d80c0817f146c1e74007800e3d5413a84a9017e266471b8f271dbe04447ae959b24aa07847a7804904523be2088c4a913323c9c0888f571c6e3b7c6388ef9026a3f7c05184c91e9d04461458e371dbe0c640f795a903b2133478886d11fbe053c77c838301420b5413f40bf9d8609d40038f550222005c7ad82a10952360495593b7133200d476f813505023c9c77c81ef06320e0c05081432a3e236446d8899116602fc54f84eb28da3d5a088cec3000e3d5413a8f5d054212a4a64817125563d6c9db89991dbe))) (q (ReplayFast.packedGroup 6 0xec24980791e0e0504012407980b2005c39f8f9f01563c12023c0590076124c023905d002e0ba41488069111224bc3a0808f09b63b342fe8ed4808f0164005803b0926011c03c80a91e0e3e5c259855f03520e0c14881e5021601a47d18277041a221a054c05901c202a406b8f031dae419477f40e1802e00ec2498f99052201a4444892f0e8230047d340d780b202a425a82191f02036477440ab896a08647ca40a98e7e0aac0b781e708b20bca03cc0591e6a3cc477a80170966157c0f28f36808f01640058203008e3c1c7ce83370e723e8a023c0170e7e011a02cc14708a5011e7cf83371e0900a615186ee803f17dc755401b817a159c310801b02ca06541ba9213015202aca2389f70bce17942408c04803702f4036800709261dcc00d86e5003e4edc2548d8102e251b40608e3713320a049bb8015006a13ac3cb87ed005210fc22080471e5207b47704047898a0e22014c1fd29024a94a71401f800e01b400d800b0dca02f43b98e9d271a0e0c149871f1d42035c014801f1d5500a636a80dd141a0c54942401f803e1ce475a401f852611e45b7401b817a01b400d94c9276e12a46c0817128da08d471b8999050200d49bb84eb1dda3cd43f6814301420c641c182c0803702f4036800709261dcc00d8f071d6600ec0d482bd2c0a03aa00dc6210ace005c253801f01c2011c01482ab00b2093c071807900361cfc09940e38e7e091a03cd0610522023c34d82231d76116495a96b280b3005c02384c50556005c3108493010601641488e9b1d6a3aac18587411d6d016600b807900b23a62041c73f0d0901e62b393a1094e4184111869b08ba29d403c4029802e011c00f80291d420a4412540298516005c023801f01c20bb42498083089a486c014938c81070164071906080b33a7474d8eb51d560b2caba890d27f5011e253806112de38e41889605099a06941f281ff204649aa00fc4a7002e18842b3805902de4fc4970943926ee14043ff92b5003e0aac023811d098a1cfc0d7827301061dda08ec2ab094e159c9d0825d0e7e058413e845d14ea280c1ce8acc803f124c00f8ea11dea3afc01d830e803f13ac00b84930082007c1278e132a424a8c10389312c6e3aac014c3771dfd007e28084a70ace13149d0825d0eee00a40b0865d0c6a007cb704029898a4e840b08777005206cc31d864b19a60372074c1931d410386b1c8e9d02863a6a05ec0bd01c201b400380e9023a08ec0e4823b092604ac3fb817d04c612cc2f8855905060a8c327828e8507103c76d84f505050a3e3fb840f0daa5264ae342639dd23cc40f6c64f019905f60b1823b09264ebc95580a7050211dcaa0939f1bea0e040c69367033e07b40be844f04a61ce4b1a804f1e65094e0b68f3682fb07f439c963502f907b6a7195511301067e798816d8c9e013a095ce810476124c2078f971e6a3b442ac81b71f4608ec79a80411f2e124c39c8f9d037a1cec7d2411d8926103c08e8f8b1e023e3c259855f07060a4c36a9579125604dc46f93cd04fe07bc797411d8926103cb18819f0fee04740b6812b1dae3c0c27a84b30be20a0a095c275089e07b43fb812a82db067c08e844f03da1fdcb188493081e4ebca1a828102da3c0c77a84b30daa526432795c683db07b4259836682db1fdc0a5812b85aa1ce41bc8356823b04740958c1b03ea12cc774411da86a04740a4c71f1de904760a4943503fa05b40a5811d0402566c39c84592c6a045460f412b9dae0a3c78140e980da02f407080070b7203a408b823b02c62c140ca8c0913da0064037944713ee188c283880f025607267bf8f8f04a63cba095c12b2b6e3b940e48253889a1c7a095c4931dda3e947c287f304cd03a603680bd01c2001c3b980e9025611347bf412b81c21dcc003806d017a03a47c7812b1f220a4c38f86d51e5e50d4773803f141a1ce47c6412b81c21dcc003806d017a03a47c78f011c1a3824249840f096a04ac773803f02860a4cabc871f18325a6c2b085631e5e3e3432686410552098c44287431196203c7c982530fe23222095d3af286a0a047118f2e81d304ac0cf82bb089a3bfc2268293029603a4269845e85ab1b4c249840f0aba5b444c0894d2d0a1baa15dc1490576078c25b835703ea3b5c14986d5007e283439c833285771fdc9d794350502080425b90a7056307d477a41498fee052213ac14b02ba3b5a0f1c2fb1d75052625a849302924ebc140835501ca03a20a4c493029209941338ed6833f475c783814b09260ac47c2412ba96225bcb0281e3025658bc22b82d10a0e05241ab8347252213bc3118d43101e09d46c582a9073e338a05ec0e100da001c0cf80bd05760b541668eaf1d660bac75542d5800e01b415d8d9d05aa3acc75792c1051e0dc474d42d580da064484d8007081e00ec0058f9708f63e8a15dc493160a04d415d8eb31d361fdc1338eaa8577002c075d1d720b902f6003806d01c2067c07580bd05760b36005837e85770cbc15240bd800e01b4070819f01d602f475784b3054902f6003806d01c2067c075800b05763e8cacd80bd06d50aee003806d00163e5c259849306c1067e756800b1f1d03ae0758493296225bc095962f054a0d5c09d836081d703ac8eb800b271903ae82e8e9d1d323aac25b826481c301b400380eb033e50bc0b192a71f06005c0708f911f16) (q (ReplayFast.packedGroup 6 0x4b92012c3172b364ba425a93fd057a58fc249840f0152026474e8365027a0e0c36b8385004a0d8a054ce9f05e23bca04fc121264201e2013c4a902d637842b682ad004e04bcaa094c707be06340c2875f0ed610dcafd408f89923f7a03cc64f018501361008ed080973ae44908ec880533ca46388ee0804b1cfc0ba401b801201b40038773003600940148e0f1e320dec049804b1f22085c5f9959b05a6426c00a802300a63d940d084410e3e08a4797404b81463d9402b804d2c1e3b9c7c590651efd00c6a578f7e8053009400d800900da001c3b9804b005201e400b80310926038c0498eb90fee099c7644079802e00c40b393cd0e7201e40498ebf0c563b3a03ccf0d0c563c72014c04b002e124c207959b24aa426c054808501b6086c0108015034612c4220815700f21fdc5f78029279a059c0788ee88053103cb38802880f3068c70d835d1f2e2d940b386b1279a13ac79a80412911012e20780ab024e012c11c80ad066a01e4018808f0126143c7664079824e4a9c03c80931d72027c11640799e363b64786855903d6190a025c12700961b943fb80c7066a023c03c80d709ea0d6c1a2895480f3124c20781831f321b5403c40d7863a083c77440c780961fdc249840f02ce0134a4b93cd01b611dc0ab94570702067c28782528097049c06b8335011e031c7d18eed00963e5a063c127066a023ca3c803501c203a40758f6d0882031a075c0a3013e1cfc7b440e99dde028c77040e1855a12ac03992a700c6124c20784c927fa26dc15e812902c21b4436d80e101d23cdc7cc822f03de12cc9c040e9a7fa0b3c04f873f0d263e5421d843f289d03867748edb05c6540a047cf211e36023c76c40d780ee010c0269479017902ae24980ab066a035c11c80e10062038c30480931d721fdc30f84f50c31038e2498ed90fee099c78b40e1855a4a9c07080931d723afc27a828b1d723b24086850701f22dca070cebd1e1a3b6409088d901bb4a8ca578f1681af15cc26681a3111a0694a239021136e17ac1689355031902f60e58f6a815715cc2498b5115a2059ca2b803104724f341c083511d7e1fdc0b640a9802e566c84d80db1ed6068c36a962b297a3d9a047c5592aa22534080407989665472026c0572c1e1ed4076404baaa2253498640258012013400d800900da001c2078317004a566c16984cf060640840d1962a804b0c5c97480a3004a3a7c753815700ae583c1b19551129a4c547554025881e00ec04c80db00ae11ec2a9401b801201b4003801b00960094780838306f605dc7c7829300f23e44acd909b1eca4dcc220871f1e5e0aa439c8459199901e67c782930926077c7b293fd057a55d44c0955d2afe3e343a18f92804b012c004801b00da001c249840f02ee009400f8031011e1824084402580f2566c06d821b004a3c1c77d87f7052611041984025a13605fcacd84930aba04241c18f6b004a047c25888b31266136a03cc493081e01e430480a91e0e1fdc1498331089a3bfa054c60900ee157408483831f46072c25a86d71ed611c44db88b30d0d023e75e8ef31e3e12dc2aa40799e3e0824790404b80120c5c004806d000e012c00b808f1d5a01e47c7408f800e01b4004804b011e005c04c959b054a12c4753408f802e3a7c78f807982761ce413e404b80364ba4051804b009b3c6404c8eac809712d4249840f0096026474e8ea70aba0e0c36b89b708e205fc876404b9d3e3c840068ef2803f3bcc0498eba80370d4c78c813d1e0100260368007017a006c00480f51d0a007c02582cd2719012e00f8e8520ba3acc38f8ea1009a3a14249804a803f129c9df801f089e08dc39f8eb0803f129c9df856d02ca4b8400b8493003e01e40478eaf1d323ad475b86d705960d32047c08f058e3b3203cc1650ada51646fa8185031a13443b3831a809b3abc0058f968097012c6e5831b025a3a9a025ce9b008f4194755401f8ada0594970801f25a203a42498041037a081a00fc73f01b9002605e806d0012360401a93b7050238dc0b893cd0036001c00f844d109a011c77f84b30926103c2af83832af252640a188c31db6193c0f78111009d011e003806d2992556200fc00700da02f400d8009003e360401a93b7050238dc0b893cd299206c4014804702923c1a023c4b3000e124c207855f008e1c7c1198eda808f001c249840f1e6a3bb4768838303de08940a180a106324a24026804b24f222d4458864b118e2264951820501724fec97240299f2e1c7c798401f9b0200549db82811c6e05c49e694c924aa011c226884d24363bfc6c0801524aa38dc0b893cd2992007c2af93b7050205c49e68493081e1b4caa689812afe51c40148f390e8658d2023c0471e0e3bd47118f08808f007c0fe8e23096a1b4c7988edb0706157c0a1810a803f3e5c79a8eed18e23e8a004c01b017a01b40038773008e3a7475783830966157c00f8e99030e002475a80171d660a4c36a8bc9116e237cabb81228013157c25986d705962f2444a88b70011007e7578e9d0926103c00f843f089e4b04758959b08764ff439f8eb50cea0af49ca8eb2803f3a74757855f09660e0c249840f003e3acc14986d5292609545e4891b057a237c9fe951f1d565ab4753401f9d5e157c2598493081e005c75a86d7003e52da023c00b008e02a41bf8047089e01e2054c44f0016) (ReplayFast.packedGroup 6 0xa684f829f08b9006e00480950052000400482e5005a004c766801b05ae294a00dc00100120b9401680291d9a006c015c2eb1d9100a6000800905ca00b40838009012a002400d86d3002600a4a3684eb003a05c4254800105ca00b45448ebe8053002404a800100120b9401684b51d9600a475d8b0500e100a6000800905ca00b4765801b096a124c20780fe8037002400082e5005a0efa009c00100120b9418f4001802e00ac0008013254e3cdc00d8f911c6e0024777809d012a036c7698e81019e3c2200dc02b0036005c0158001002612ac7b684410926002495580951dde3b4c0588e811e11004e0e282e5001100060158013094e00a40008e37291a002400c809d047a036a000c013005200ac00b800100120b9404d8dbb10a2091474d80471d5d00a6009802b00924a9c71b8009013a025406d802900a200c475f80cf1d7100c602492a700260024015809d01b6025401480511c6e56a4018821480a3376c6eb807f1de900c601580130092002404a809d01b600a42208e37254e005cb17855f00623cb40678ee480533bec0148ec48093004c00b802b2c5e000400482e5013636ec12b824525823a74757855f1d5600c6249840f0bee10aca5b40138056006c009811700a24a9c01580091d0202547628dcd1ba201fc75f40138056004c00dc0db013a0022009c051254e12ac00492ab012a01b4220801b0026078a00dd2a71e023cbc0678ee68027014495384ab255601b42208017005658bc24980490026136c497890f0062005c015962f0926136c497890f00364fd408780411db5012602892a709564aac036844100120b9400b802b2c5e124c266819b298258140d283f500920b6c19d83d707ca4ab40f485ed09b624bc4968919085a14442f58557281901b60158f651df63ca4770824104ea1574020831909ea028426c81030201014600b802b2c5e0004004805105ca026c12b8ead1d560024087830705fa2c1412f400181b60bdc18b80010fa10146004809b1d5a3a742ae8eab0056002404d92c105ca095c00b962f092607540724029ab523e0c95380291ecd00ae00b802b00a23b4c02fc09500110146015805f002e002404e92a7136e3c8479b819103a100ae00482e500a2041c02880090056017c264809d254e38dc7ef8f0d1db2033c7794051801200ac02f81712866025471b8d8100320bbc0688009002e1b94028802b00be01340b894331c6e360400c82ef042a005417284b50926103c9fe9221057a10fc0e082e502e250cc036804b1e1500ae02f800900de00ac7c5809d14a63c647c192a71d020ad2015c06f001212d402f8493081e025495380731d9a00ac75f4073a54e027417280170992015c4db817f244247f421f843d0a2201cc78d8f831d020852039c1251f5901be00482e500e6041c02b80730012021404e960f1e2e1134037408580e60024042809d1e31021602f8b5100e6002425a8017013a4a9c78b8ef305420992039c05f12de002425a84ab012a294c95580719d920cac75c403180623b9a037cf191db23bcc159938a80bf002417282f700120b9400b81c500120b9400b805f1b76091404d8eaf136e064474e93fd057a12d4249840f00db0a1436b825480bf002404d938d00120b9404d8dbb12de3abc0bd8eac809b129c02f84c50ace058436d81ff02e218849708489274202fa025ce8102e203da012c25128c202d200fd58d0d09006e7b18ee5020a3bfa009c2690311002603680070ee6002400d802501b6024c009856d003e12a40b58e37291a26640398019055a04bca63820b07be06340c2875f26ce175c194804b03c23b140fb804c809702f426880e90152053c5fe401f8026036c04c83171d4e4b046e580a325d2005c1699255099e0214759902116ca068438f86d505263a84130801f060e283439c8eb0803f005401084cf02d2516412c84690d62511c3b587e728824aca009c0db0126124c02584a91c6e2664009801f1d8a3afc75c81f700ea013400b82388027103c249804b0952266471b80890e1a005c92a909b002a01240bf806f00e204dc14080131dea3ca46f38deb1db63cd405083830daa24942588441007e37c408d8a0d0216246c0f981f11162158c21792a30cfa52040e689768027124c20780410026193c055871f08823bec05085748157368c77040139e0e004c77640898926012c2548999011202a679b80a31e510226249804b1c6e03a406d809301123c247b6892103b5022605180751df5012e06d8099062e3a7475392c1027a12c405192e9002e0b4c2678eb3204205fc492892f0e7630fc30984da804b01b4004801b000e00942b6804b095205ac409404b8ada018c18b80770992566c9fe804b013209ec25381ab02c1012e18b84931d3e0a4401d804b2a563b6403480dd1115012e264818b094e3c5c78f844d027500963b9800700da002400d80250952266471b8089012602a4acd804b003d02a601284a9133238dc0548ef51db6248479640a98126009471b80a9003e08e403a8eb88153009425489991c6e4ff415e80a901560a8c056843f089a135421d86751b5e3e1a056ce2303f902ae7838eed00ea3e8a054c4c900ae17544db81d90e7e03ca044c007081e3bcc7868ed9070607bc14580130286028418c808911620462044c0411132231495180b9040a52bc04480df0462)))) (q (q (ReplayFast.packedGroup 6 0x5740e34029894200a2007c4a3001d01f6151807c8253051c12440d3895e034a017c33d005d0366250858e8177103c3394071812a2f840388b050076127c06382cb035101c606c80f680d71b4c277849b081e130c2ae806b028a028403888f3113e253405d407189421d5a026c40f09861b4c0c44007800e463c094400780e2001c0c381850097128ca114007809a01c4025800702e90626ae1949a82eb130c02881ad081e06dc10e8559024e2c140894071938e01c2025c093000e012c03980fd094606140ba404b8126271c0258187800e02220bac1752859012e14683412829001e03f8dbb009615ec003873f0015012e2bd80070152025404c8be1093e012a069c99b1672034a0c2c46b111d002e091800b0129012e32582cb0095060e0b5818504f103e600e804d030638dc0d8810d02d602a40c280f901ed061625483290f321e7cb3641839c6e060c05440fb812a03ec063417782ee03da07cc0f904f1060e07b8075018d03eea1f92b901f505f622e81b1021a026407b809501f213cc342864b170e0adc5c6409fa3ae043c08f943b01b9013600e81b1062d00d648a88dd0d050076044800780fe001c01a8093003a00240c784c302e250cca64870d04de0214054873d009a0b2405c8183022100768eb800902e212a404a801d151202a200ec09f010a0b2424e840f09861b4c0b884a905320074a3a84eb130251b4a6e89290222189473b80b8813f12a44cc92ab0152027c07b4035800e024c00484c302e205f40888035299250cc39e8085015202e41648183902e070a01ac12302e212a46c093b71512025401a82812d8202a20bec17109524ddc0be81230e064eda0bec4a902e24ddc3f686d302e212a49db8a89012a0a0456d80a88003000419c417b80022fa20bbc00104d505d6000824c82db0004157414180024f72099c001245d04be0008e04825b0004818412b800240ba094c0011fcd049e0008fd0824b000487a412380023de2090c00123d5047e00090f6823b00048cd411b800246da08cc0012439045e000922282270004815411180023dd2087c00123a1042e00091cc820f00048e741058002437a081c0011cd5040600090f281ff000487c40fd800243c207bc0011dc503ce00090fa81e3000486340ed80024352075c00123a503a6000922881cb00047bd40e3800246c2070c0012235037e00090be81bb000489640db800244ba06bc001221d03460009128818f000477e40c38002448205fc001222502f600090ea817300047be40b580023dc2058c001230102b6000918c815700048bd40a980023caa04ec001231501ce00090d080e300047fb404980024642004c0011d8d001e0008007013a294c9089029243a45948d78f83286a4ebc8e5921f23160a042288008802713142b38160800f000400382e514a6024c0cc800105ca1c346c0845d008a09b415780950d0a0b741938c8c800f022400080930952004c8a490c720ce45a44cc9143000e45ac0248070800f00042548999228619240034013800236040228013299201cc86a907d236601248bd40139b0201140548001239e48b4669801281532f8400093b70502360401a8f791832025204ec0011c6e3aa204dc0011ec102660008f76812b00047a8409380023aa2044c0011ee502160008f3e80ff000478a40738002466c038c0012992454a037c001239501b600091d480bf00048e0405180024032025c28d290501263258006808f00dc0d4401b895215b400d4041854613d40ae807c806313d40dc402989e22dfa00dc16b0b65004e38f8f328013010460c400782424c84061400180020024003849705ca004c7a784110962026c5c783591d4a3a0477c801b1eba133c0148f551b0256a49db8015008a3d5c140928d1e4e157c13840298002002400380131e9e104425882e5171e0d6404d81131d49006e000800705ca004c7a78b8f01363a941ac8e811df212c42088009092e006c7aa8d812b5201147ab85df1e4d006e0048001000e0b940098f4f171e026c75283591d023be42588411092e03fa009c001000e0b945c78001000e0bfc02b8031098e006c00080070012004c7ab84b306b258344db93fd276e360477c817f057a0a04022855f0daa3c9c9d388db1ea600a44ae85f72b5900c6000800705ca2e3c00080311eae00247ae86d30036001c17286e500ae132404d83591d4a583477c855f050e132402b8f5f0c4a1d240eb84c92782065c272852309c65402018c001000e0b940098b8e8037000400382e5171e00047aa801b000e004c17f80011eae12cc00482bf000d006e0008359000d002600480011eb5002600d8001000e027406d800909564aac95382e5171e3c9c76f8e81060900ae14280fc8037006c000800705ca2e3a00dc0011eb6002400d92a70002005c7ae8007058a004c7ab84b500ae0b94793857d038619d440b843b1ebe10fc1ac8e370095006e00492a700023d540098f57000e005c7ae84b51e4e51ec2be88dd0cea24d4153843a80270004003896f06b1002600082ff000d000602f800100120b94016802b1d96004c00d82d71d9900ae000800905ca00b400d8ecd00563b4200dc01300020024172802d00623b2c6e7801b1da60304083403180020024172802d24e2041c764800100120b940168ed10fee0a742498267069e3ae40a58b051d75) (q (ReplayFast.packedGroup 6 0x12fc36b80830129003e014800f026a024c14880f725020442007c0290126128c00780472c09003e02689390522003c07f928101d1003e148800f01be4a04068404d89464ff4023c2bd01ee011c063404b8e7e2f82014c371151a003409680eb2436074a006c09501260034063400180020222001c04d0c622e5a000c0b500060002002cbe108ba2e1a000c005005a0474002802d000201fc302810f009e04149cc8028802303540994001843e0014073860500020394302804b0246261c14e86d307e649fc08880a516a2031a000c157025604b400092330da6261c1f9912324fe044c00880a5070259cc0934005800a021201ac17b00690016028807f05ee4a9c07b80e5015200140a3405180fe0bdc07284ab292e0a1436b809502ae031c0a0855d12ae4e72002c0051139013e087923301d5012e091923301c9009603081ba800b2374a3d4003816a000c016806f004a03940428123246626046729287000a073a012c02d00de03ac028811d021e3a0491984a10fee03844c089870aba052c93f85fb0b26017c2f7896f0215000e05a804b254e024c10880e50946057c012808501ee0a6c01b80692502223c08888dd0006118c0638381111900960428025013646b404a4025810a000c063802527f9000e16284a32ace000c0d4404b81ca012c044804f0126021407b8e81061a031a027cf830125012e05482110522012c251888f06ee2374a3d8081017d011600b810e807f03bc0fa402b8fee0e0c0274007800e02d2008c3eb0fee0ee2003c00701ca005c091802b007e025424e826f002201dc060808909de0a743fb8045160a031c2ae814b0b2a25341619574808b09bc06080890fee0254277849d0a0e03dc0ae8045018e15742ca894d24be0504945404582c626ac40795b6807f00ac03b80850ee6004402280c1007e4aac24880890152010604a87f709de1b540c3403f810a1dcc060873900821fdc250803f0daa01ec0bd818680f70414083807d019900fe05880731e6658d401f86d5052623fa022c02b008a4f3411d8d81026e031c044829300f607d203ed63500f902360a480e080fb19240584041823201bc228807d00dd0046008809502220224020840f093a13042ac8739010a1cdc05980b880830254088808917c2026424e84c109de15640204011822201dc0158095093a03d406384a9255603dc1c1855f052613040508143153e55e445a80112ac901de03b8dbb0126002c015c02b00fd018e031856d02c100ae01580c8811715b4031816104ba0232015c01701220214015808b1c6e12a4086809d013e266405480fb01ed0276254816b1bc202a4254816b1bc205dc0c180f6811701dc18b402b8056021203ec71f013900ae045802b0129010632386d5017500ae044840f093613bc049802b0246044426081570daa52fa015c4ef0c0a00ac091815700fa1fdc1ad80a912aa253415488dd24be02bc14980c7014e15cc0b3954117c900ae277810d0a0e048c0bb80f7008200ac05440d58212036a069c109018d032600380e4818707bc039406782a62f7a003c00700cd020e24d840f28ee4812003c091000e0212032c25d02c1001e003808b00cd01363088605022d00d6278810480570aa41498b72800f00d404a8093009a019c003802b15a2031c04183ca8057001c0338605093613bc26181230da600ac3da80c6800f019c277857b0552001c28380f7021a05dc5b992a702a213bc5b68605172e048c3fb80c917360e8c2d08b82809b024c01a83fb011100d604a84c30126013403284ef093602a401a812315a20362026c04d012a001c032857b09de141c0338605021a05dc5cb87430c6101ae489927f06b5019e003807e806b00d4a4d404d812a001c054809300fe02645f0845d02fa192c03284ef09360f2c20d80c7122a2b440b393850246045460f965b0b0a0132032c07701f20222015c13f03022474b2a401d824204240614007803a001c0158095047e044200ec01d00d6024c9538007005604442ac8085098602a41928094803b001c03584c3012a126c0c28092800f001c03b81b1003a01946dd40078112035403581b100ee00740328007055605bc39f874101a62f8422e8067013103560448175012a06c403b801d00ca001c035873f08ba01dc04190610556127c07b93fb121a497ca0c80c702ca1d0406a806781721edc6768067184505d6015811080d705d404a812300ee06c4032801d005604442f7849b09de103c03541878c9e526c151882280e3002c049406b8da61fdc50a402b812a01dc0d8807100ca0074035849b0986061c582802b018d061e04a8077036201c4032801d00d60b2417284ef0af61c3428380f702ba061c06381630659061e24d84c3005501ae03b81b100e2019400e8095093601ac2618085030b4a9ca1780a902c6036610e80c680d70254035812300ee06c40388065003a103c261923301b226044c385570aba24a493f80c7137a0654a66881501ee061421a84c5031d01ae0918095010a01dc0d8807100ca0074277806b01ee2c14a1a80c70152052c03e406b80ee06c40388065003a010401f806b015208ec06341858fee1284278815d005216542f685570aba179c0ca80c680e301dc0ba80710e7e36ea038c071012505d603b8093001636ea08fc0dd1836047a098d40f0261013624e804c828f) (ReplayFast.packedGroup 6 0x24042817900fd001600281228007001c00282e500550006003896f0026000400a8e390006004c26681a526aa003a00ac01306220002001c0030ee60b941a180148007000c26680130002159c41280158026066c266805d0031000e311819b099a004c00093bb10424f042b3801b000656cc030896f07fe0b9ca5d81a52ad21494af188fd14721dc427f86e3057205842d5805a8007000c00a877302060b940164015802a006c4b795e30336188cad984cd2ad1000e00d8015003e138c009850500064ada00fc015003625bcaf1819b0c4656cc26687652ad1005600d819b0c4656cc00984cd2982008400a802300ae015402980010a4a159c27f8775104a4e5c0128095005a581412d875906de0be4110401b8c46066c2f180130001006616d96048027005ca58802d008a004c037811d003215cc07094c100ae021c0fa40199346005c00994b1099a00b40368045023a01bc25087ef2a0e04c414493a501c213ec4c04013a96201840ce802a80230e0c0ac8037058a19ac1a481a8801f20b40d3800e800b001400b8e37000100169538004801b002403f4005801201fc0068017000a000400980d70706050c00b8049000e56a49db94c9015a0a04055855f13065412002c00d0026005c00380112b52532400280e3023631c405f400d8012004c00b80f1020a03fc06180df00e62dac14588d911b62314459801901da49b4092800d017a006c18080fc80370a2c00b80ff0026037c5b588db1166006407680072b521cf4080803101e50036145801701fe004c06f8b6b11b622cc00c80ed000e13244b7800d136e04042728031000203cc0b892e08033004c06f8383000e041400b942f299204dc07e849b00524cdc97a40138022009c0b5856d0026550400c948c8027004c1138006802738dc0038e81003605aca19856d05b20254255862f011e115c70982f51746063485b80130e7a05b2009cbc119560ecc649400f87ca4082006c05723fa10f2004c095003a001c00480a9001a02141fd80930026048c00f800e8027003404281b1012a00240548007003a005c25380471332132402b80930522054c01d849f00d2223c44388dd24be00cc063801d000e13242538063002e00bc39f85f509f9003600381b1012a0b94016800901524a9c0064009803a00240098035800e00ae0168094803f04ec21f801f1c25004e0048123054607bc36a8013018e050409e827f11b2237444c888f0072024c71b81772b2a03da009c00902460a8c00381fb002605a471b8259012a024c15c93670c9e019a009c56d0012048c15180b5000e07ec0d88177021a03dc0c1814f063200f4049800f057257342678b71111e57641948c3b11ba00ac0da8763037e147a004c0b5025e001c13781b1002e129c07280090026011c264808b02ee03dc1458319029e4ff415e944d11b2226404b84f30129004e00481b1002638dc17b401383f606c40bb810d01ee060c17b4009802e0394253800700c204bc13781b1018e04f40048085052e0facb3481dd02220c64266856701ee05840b982f68013001c00b81b1008e031c09e80e5094e0184097826f02822dac46d88b32c3204440098009012605cc03a80f68013005c07283370129001e0038008806706a4a298128806312fc109402b80562dd467e854919e500ae0158b730a7a33da015c5310a5e2de2000c0070001007600380110246002404a802d0112007407b84f5006600ac94c8915121a244c46e925f24fe00d403f815100624c34a4380c7022202e4a07873b008d00d600380091d02031c0a2803e8057001c0048095002200b4091864700560262019c007012a13d40918009005a024c038815b052a01fc210800f0c8e1ce404c401d8022022400e80070022002404a802d00571ce4000401d8246025404c8647003a01fc05a84ef02721814035401d800e048c0048095005a126c03894351d0202a401580c68023001c00b8000801b0b9417b400581ee033c063400382de129c266819b0ace0c449bb93a325c2483c1a184a700c213342b38065244d00060048089000202d400680050022000c74080b702ee0434283803508ae063c5c34003816a00040068011000a000c00e402981fe031405e401d8a0e00d422b818f003a1fdc1498d8b19c64ad41548d430706023200ec11f021d0046002800300223a045a88167016e115c0c786290c0a5c02008c029016e181400e80a3002100a69559435275e11cc2488281005200cc0cd893900820ac2019c2f9204100a609980dd018a0482002c005036218140198177021a012ca078629005100ce264802f136e58fc02b82e50ee6010c02580a716ca059c01986b1279a07e2025c005136e05fc001860501a6043c06e91d7070d0016002807f136e05fc02b8e81298203dc0638095022217bca8a400580fe4ff415e89b702fe000c74093af0502048c063814b0455000ea3c80430a0e00d40018457031e0014086807f02ee2e1a002c2ad19c651e400a92a71d0258cc9488d4305160e0c06b4003a8f2010c01a8507009606c40bb810d000a1cf4001404b8096367403f404b936e05fca3c804301ee031c04a804b1cfd0036000800d0169003e091814d01c90036007800d008d00a62838035172d0036049800d001e015cb07807f02aa039408885590051011e07280a30135003600680e48053))) (q (ReplayFast.packedGroup 2 0x24c00e8007052200140428243131e235c3359505275a031a002c01701ca1b5c0008111097e000c04982910002044400e8007012a3a14207849f018e01640a0855f2455000e0028003010a007471b83fb001e025424e840f000e039407b80a9001a1b4c03c80011d02230c088946b018d003e0038003003a) (q (ReplayFast.packedGroup 1 0x34001801d0126005c07284a70002189440295d1018e01640028085002203dca1e80950e7a2f8427580ca800302e400b80e50002044440b84bf0006) (ReplayFast.packedGroup 0 0x180010069000e000800301260024005807e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41109 : (runProg 6 (evenMask 217) (s41109,get4 s41109 0) p41109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h85 h98 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3195,(R Z6972 u98 98),(R u1 Z3 1)⟩,⟨Z898,Z4148,Z7786,Z898⟩,⟨(R Z1653 u94 94),Z5127,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2446,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2446,Z2446⟩⟩,⟨⟨(R Z347 u72 72),Z3337,Z7113,(R Z347 u72 72)⟩,⟨Z1095,Z4344,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z5315,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2619,(R (R Z6602 u104 104) u108 108),Z2619,Z2619⟩⟩,⟨⟨Z588,Z3604,(R Z7297 u98 98),Z588⟩,⟨Z1238,Z4560,Z1238,Z1238⟩,⟨Z2150,Z5488,Z2150,Z2150⟩,⟨(R u120 Z2793 120),(R (R Z6773 u4 4) u68 68),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z726,Z3810,(R (R Z7523 u98 98) u104 104),Z726⟩,⟨Z1447,Z5002,Z1447,Z1447⟩,⟨Z2333,Z5730,Z2333,Z2333⟩,⟨(R u57 Z2950 57),(R (R (R Z6864 u4 4) u68 68) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3240,Z7006,(R u65 Z25 65)⟩,⟨Z930,Z4188,(R Z7806 u104 104),Z930⟩,⟨Z1737,Z5152,Z1737,Z1737⟩,⟨Z2465,Z6038,Z2465,Z2465⟩⟩,⟨⟨(R u1 Z411 1),Z3432,(R Z7147 u104 104),(R u1 Z411 1)⟩,⟨(R u30 Z1112 30),Z4396,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u37 Z1913 37),Z5361,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2651,(R (R Z6717 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z643 u5 5),Z3661,(R Z7362 u104 104),(R Z643 u5 5)⟩,⟨(R Z1354 u94 94),Z4610,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2217 u108 108),Z5566,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u120 Z2837 120),(R (R Z6791 u4 4) u68 68),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z764,Z3840,(R Z7648 u98 98),Z764⟩,⟨(R u30 Z1510 30),Z5039,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2368,Z5778,Z2368,Z2368⟩,⟨Z2998,(R (R Z6880 u4 4) u68 68),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3274,Z7024,(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z4248,Z7836,(R u91 Z977 91)⟩,⟨Z1819,Z5178,Z1819,Z1819⟩,⟨Z2547,(R Z6256 u98 98),Z2547,Z2547⟩⟩,⟨⟨Z485,Z3470,(R Z7181 u108 108),Z485⟩,⟨(R u21 Z1150 21),Z4452,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1973 37),Z5431,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2685 120),(R (R Z6736 u4 4) u68 68),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z676,Z3719,(R Z7401 u98 98),Z676⟩,⟨(R u91 Z1382 91),Z4664,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2235,Z5661,Z2235,Z2235⟩,⟨(R u120 Z2900 120),(R (R (R Z6822 u4 4) u68 68) u108 108),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u8 Z791 8),Z3883,(R (R Z7733 u98 98) u104 104),(R u8 Z791 8)⟩,⟨(R u27 Z1554 27),Z5078,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2392,Z5845,Z2392,Z2392⟩,⟨Z3077,Z6905,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R u120 Z3299 120),Z7064,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1026,Z4296,Z1026,Z1026⟩,⟨(R u37 Z1875 37),Z5220,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2578,(R Z6456 u98 98),Z2578,Z2578⟩⟩,⟨⟨(R u27 Z522 27),Z3539,(R (R Z7250 u98 98) u108 108),(R u27 Z522 27)⟩,⟨Z1199,Z4502,Z1199,Z1199⟩,⟨(R u57 Z2070 57),Z5463,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2740 101),(R (R Z6755 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z698,Z3758,Z7458,Z698⟩,⟨(R u27 Z1400 27),Z4728,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2294 37),Z5687,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2932 121),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z822,Z4098,(R Z7765 u98 98),Z822⟩,⟨(R u91 Z1592 91),Z5097,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,(R (R Z5970 u4 4) u68 68),Z2429,Z2429⟩,⟨(R u121 Z3142 121),Z6934,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3205,Z6979,(R u1 Z9 1)⟩,⟨Z908,Z4156,Z7791,Z908⟩,⟨Z1657,Z5132,Z1657,Z1657⟩,⟨Z2450,(R (R Z6005 u4 4) u68 68),Z2450,Z2450⟩⟩,⟨⟨Z352,Z3373,(R (R Z7129 u98 98) u104 104),Z352⟩,⟨(R u21 Z1099 21),Z4358,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1901 101),Z5325,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2630,(R Z6618 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z603,Z3619,Z7304,Z603⟩,⟨(R Z1248 u72 72),Z4572,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2166 u108 108),Z5494,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2799,(R (R Z6777 u4 4) u68 68),Z2799,Z2799⟩⟩,⟨⟨Z745,Z3816,(R (R Z7539 u104 104) u108 108),Z745⟩,⟨(R (R Z1495 u85 85) u94 94),Z5013,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2342,Z5754,Z2342,Z2342⟩,⟨(R u57 Z2955 57),(R (R (R Z6868 u4 4) u68 68) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3257,(R Z7010 u104 104),(R u65 Z29 65)⟩,⟨Z934,Z4204,(R Z7810 u104 104),Z934⟩,⟨Z1782,Z5158,Z1782,Z1782⟩,⟨(R (R Z2483 u104 104) u108 108),Z6056,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z443 65),Z3437,(R Z7151 u104 104),(R u65 Z443 65)⟩,⟨Z1133,Z4412,Z1133,Z1133⟩,⟨(R u101 Z1940 101),Z5379,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2661,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z648,Z3668,(R Z7372 u104 104),Z648⟩,⟨(R Z1358 u94 94),Z4624,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2222,Z5588,Z2222,Z2222⟩,⟨Z2845,(R (R Z6797 u4 4) u68 68),Z2845,Z2845⟩⟩,⟨⟨Z771,Z3860,Z7656,Z771⟩,⟨(R u30 Z1514 30),Z5063,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2374,Z5788,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6884,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3283,Z7035,Z88⟩,⟨Z985,Z4260,Z985,Z985⟩,⟨Z1824,Z5184,Z1824,Z1824⟩,⟨Z2554,Z6304,Z2554,Z2554⟩⟩,⟨⟨Z499,Z3496,Z7196,Z499⟩,⟨Z1158,Z4470,Z1158,Z1158⟩,⟨(R u101 Z1997 101),Z5441,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2691 120),(R (R (R Z6741 u4 4) u68 68) u108 108),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z680,Z3727,(R Z7426 u104 104),Z680⟩,⟨(R u91 Z1387 91),Z4674,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2239,Z5667,Z2239,Z2239⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z6826 u4 4) u68 68),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z796,Z3891,(R (R (R Z7741 u98 98) u104 104) u108 108),Z796⟩,⟨(R u27 Z1564 27),Z5083,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,(R (R Z5954 u4 4) u68 68),Z2404,Z2404⟩,⟨(R Z3102 u108 108),Z6911,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3303,Z7076,(R Z272 u5 5)⟩,⟨(R Z1036 u68 68),Z4312,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1880 37),Z5251,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2588 u98 98),(R (R Z6537 u98 98) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u91 Z546 91),Z3569,(R Z7254 u98 98),(R u91 Z546 91)⟩,⟨(R u8 Z1204 8),Z4512,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2112,Z5467,Z2112,Z2112⟩,⟨Z2771,(R (R Z6759 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨Z704,Z3764,(R Z7464 u104 104),Z704⟩,⟨(R u27 Z1404 27),Z4910,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z5692,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2938 121),(R (R Z6852 u4 4) u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4116,(R Z7772 u104 104),(R Z828 u72 72)⟩,⟨Z1606,Z5103,Z1606,Z1606⟩,⟨Z2433,(R (R Z5974 u4 4) u68 68),Z2433,Z2433⟩,⟨(R u121 Z3150 121),Z6940,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3209 u94 94),(R Z6995 u98 98),(R u1 Z17 1)⟩,⟨Z918,Z4166,(R (R Z7797 u104 104) u108 108),Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5137,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2454,(R (R Z6010 u4 4) u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u8 Z361 8),Z3380,(R Z7135 u98 98),(R u8 Z361 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4368,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z1905,Z5335,Z1905,Z1905⟩,⟨Z2641,(R Z6644 u108 108),Z2641,Z2641⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3635,(R Z7333 u98 98),(R (R Z615 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4584,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,Z5506,Z2170,Z2170⟩,⟨Z2824,(R (R (R Z6783 u4 4) u68 68) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z752,Z3822,(R Z7544 u104 104),Z752⟩,⟨(R u30 Z1502 30),Z5019,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2351,Z5765,Z2351,Z2351⟩,⟨(R u121 Z2975 121),(R (R Z6872 u4 4) u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3262,(R Z7014 u104 104),(R u65 Z33 65)⟩,⟨(R u27 Z944 27),Z4216,(R Z7816 u104 104),(R u27 Z944 27)⟩,⟨Z1798,Z5164,Z1798,Z1798⟩,⟨(R (R Z2487 u104 104) u108 108),Z6084,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z471,Z3445,Z7159,Z471⟩,⟨(R (R Z1142 u85 85) u94 94),Z4424,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u37 Z1959 37),Z5401,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2668 u56 56),(R (R Z6727 u4 4) u68 68),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z668,Z3691,(R Z7376 u104 104),Z668⟩,⟨(R u27 Z1371 27),Z4638,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2227,Z5596,Z2227,Z2227⟩,⟨(R u120 Z2886 120),(R (R Z6801 u4 4) u68 68),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z777,Z3864,(R Z7662 u104 104),Z777⟩,⟨(R u30 Z1518 30),Z5067,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2378,Z5799,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6892,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3290 u56 56),(R Z7043 u98 98),(R u1 Z103 1)⟩,⟨Z1011,Z4276,Z1011,Z1011⟩,⟨Z1832,Z5192,Z1832,Z1832⟩,⟨Z2561,Z6328,Z2561,Z2561⟩⟩,⟨⟨Z507,Z3512,(R Z7207 u104 104),Z507⟩,⟨Z1182,Z4478,Z1182,Z1182⟩,⟨(R Z2009 u104 104),Z5447,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2700,(R (R Z6745 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z684,Z3745,Z7431,Z684⟩,⟨(R u91 Z1391 91),Z4686,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2243,Z5674,Z2243,Z2243⟩,⟨(R u57 Z2916 57),(R (R (R (R Z6840 u4 4) u68 68) u98 98) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z806,Z4064,(R (R Z7745 u98 98) u104 104),Z806⟩,⟨(R u27 Z1571 27),Z5088,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2414,(R (R Z5959 u4 4) u68 68),Z2414,Z2414⟩,⟨(R u57 Z3111 57),(R Z6924 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),(R u120 Z3307 120),(R Z7085 u98 98),(R Z296 u72 72)⟩,⟨(R Z1040 u68 68),Z4324,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5266,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R Z2592 u98 98),(R Z6548 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u91 Z555 91),Z3575,(R Z7266 u104 104),(R u91 Z555 91)⟩,⟨(R u8 Z1213 8),Z4528,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2130,Z5472,Z2130,Z2130⟩,⟨(R Z2777 u56 56),(R (R Z6763 u4 4) u68 68),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z712,Z3780,(R Z7471 u108 108),Z712⟩,⟨(R u91 Z1424 91),Z4953,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),Z5697,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4128,(R Z7776 u108 108),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1631,Z5112,Z1631,Z1631⟩,⟨Z2437,(R (R (R Z5989 u4 4) u68 68) u98 98),Z2437,Z2437⟩,⟨(R u30 Z3173 30),Z6944,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3232,(R Z7001 u104 104),(R u65 Z21 65)⟩,⟨Z924,Z4178,(R (R Z7802 u104 104) u108 108),Z924⟩,⟨Z1726,Z5146,Z1726,Z1726⟩,⟨Z2459,(R (R Z6018 u4 4) u68 68),Z2459,Z2459⟩⟩,⟨⟨(R u8 Z368 8),Z3415,Z7140,(R u8 Z368 8)⟩,⟨Z1108,Z4384,Z1108,Z1108⟩,⟨(R u37 Z1909 37),Z5356,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2646,(R (R Z6713 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z621,Z3642,Z7339,Z621⟩,⟨(R u30 Z1324 30),Z4596,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2195,Z5529,Z2195,Z2195⟩,⟨(R Z2831 u56 56),(R (R Z6787 u4 4) u68 68),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z758,Z3830,(R Z7643 u98 98),Z758⟩,⟨(R u30 Z1506 30),Z5026,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2356,Z5773,Z2356,Z2356⟩,⟨(R u121 Z2979 121),(R (R Z6876 u4 4) u68 68),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3267,(R Z7019 u108 108),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z4230,(R Z7823 u108 108),(R u91 Z967 91)⟩,⟨Z1813,Z5172,Z1813,Z1813⟩,⟨(R u121 Z2529 121),(R Z6140 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z480,Z3460,Z7169,Z480⟩,⟨(R (R Z1146 u85 85) u94 94),Z4440,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u37 Z1969 37),Z5409,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2679 120),(R (R Z6731 u4 4) u68 68),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z672,Z3708,Z7383,Z672⟩,⟨(R u91 Z1378 91),Z4650,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2231,Z5616,Z2231,Z2231⟩,⟨(R u120 Z2892 120),(R (R Z6805 u4 4) u68 68),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z784,Z3875,(R Z7667 u108 108),Z784⟩,⟨(R u30 Z1524 30),Z5072,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2382,Z5816,Z2382,Z2382⟩,⟨Z3073,Z6897,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3294,Z7053,(R u65 Z129 65)⟩,⟨(R Z1015 u4 4),Z4286,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5214,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2565,Z6366,Z2565,Z2565⟩⟩,⟨⟨Z511,Z3521,Z7234,Z511⟩,⟨(R Z1195 u85 85),Z4488,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u8 Z2029 8),Z5454,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2729 101),(R (R Z6749 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u30 Z688 30),Z3750,(R Z7449 u98 98),(R u30 Z688 30)⟩,⟨(R u27 Z1396 27),Z4700,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z5679,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2928 57),(R (R (R Z6844 u4 4) u68 68) u98 98),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z813,Z4084,(R (R Z7753 u98 98) u108 108),Z813⟩,⟨(R u91 Z1585 91),Z5092,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2418,(R (R Z5966 u4 4) u68 68),Z2418,Z2418⟩,⟨(R u121 Z3132 121),Z6928,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3313,(R Z7108 u98 98),(R u8 Z308 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4336,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5296,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2606,Z6580,Z2606,Z2606⟩⟩,⟨⟨Z578,Z3598,(R Z7270 u104 104),Z578⟩,⟨(R u120 Z1231 120),Z4544,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2138,Z5479,Z2138,Z2138⟩,⟨Z2788,(R (R (R Z6769 u4 4) u68 68) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R Z721 u94 94),Z3787,Z7503,(R Z721 u94 94)⟩,⟨(R u91 Z1428 91),Z4963,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,Z5711,Z2325,Z2325⟩,⟨Z2946,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z878 u85 85),Z4136,Z7782,(R Z878 u85 85)⟩,⟨Z1649,Z5117,Z1649,Z1649⟩,⟨Z2441,(R (R Z5993 u4 4) u68 68),Z2441,Z2441⟩,⟨Z3179,Z6953,Z3179,Z3179⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3196,Z6973,(R u1 Z5 1)⟩,⟨Z901,Z4150,Z7787,Z901⟩,⟨(R Z1654 u94 94),Z5128,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2447,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2447,Z2447⟩⟩,⟨⟨(R Z348 u72 72),Z3339,Z7114,(R Z348 u72 72)⟩,⟨(R u21 Z1096 21),Z4346,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1897 101),Z5317,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2623,(R (R Z6604 u104 104) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R Z590 u4 4),Z3613,(R Z7299 u104 104),(R Z590 u4 4)⟩,⟨(R u120 Z1240 120),Z4564,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2162,Z5491,Z2162,Z2162⟩,⟨(R u120 Z2794 120),(R (R Z6774 u4 4) u68 68),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z728,Z3811,(R (R Z7524 u98 98) u108 108),Z728⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5003,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2336,Z5736,Z2336,Z2336⟩,⟨(R u57 Z2951 57),(R (R (R Z6865 u4 4) u68 68) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3245,Z7007,(R u65 Z26 65)⟩,⟨Z931,Z4192,(R Z7807 u104 104),Z931⟩,⟨Z1765,Z5154,Z1765,Z1765⟩,⟨Z2471,Z6040,Z2471,Z2471⟩⟩,⟨⟨(R u1 Z415 1),Z3433,(R Z7148 u104 104),(R u1 Z415 1)⟩,⟨(R u30 Z1113 30),Z4398,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u37 Z1914 37),Z5362,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2655,(R (R Z6719 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R Z644 u5 5),Z3663,Z7365,(R Z644 u5 5)⟩,⟨(R Z1355 u94 94),Z4612,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2219 u108 108),Z5574,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u120 Z2839 120),(R (R Z6792 u4 4) u68 68),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z765,Z3854,(R Z7650 u98 98),Z765⟩,⟨(R u30 Z1511 30),Z5057,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2369,Z5780,Z2369,Z2369⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6881 u4 4) u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3276,Z7026,(R u65 Z66 65)⟩,⟨(R u91 Z979 91),Z4250,Z7841,(R u91 Z979 91)⟩,⟨Z1820,Z5180,Z1820,Z1820⟩,⟨Z2548,(R Z6268 u108 108),Z2548,Z2548⟩⟩,⟨⟨Z488,Z3488,Z7182,Z488⟩,⟨(R u21 Z1151 21),Z4460,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1974 37),Z5432,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2686 120),(R (R (R Z6738 u4 4) u68 68) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u30 Z677 30),Z3721,(R Z7403 u104 104),(R u30 Z677 30)⟩,⟨(R u91 Z1383 91),Z4666,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2236,Z5663,Z2236,Z2236⟩,⟨(R u120 Z2903 120),(R (R Z6823 u4 4) u68 68),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u8 Z792 8),Z3885,(R (R Z7734 u98 98) u108 108),(R u8 Z792 8)⟩,⟨(R u27 Z1558 27),Z5079,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2394,Z5850,Z2394,Z2394⟩,⟨(R Z3099 u108 108),(R Z6907 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3300,Z7067,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1028,Z4302,Z1028,Z1028⟩,⟨(R u37 Z1876 37),Z5221,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2580,(R Z6464 u104 104),Z2580,Z2580⟩⟩,⟨⟨(R u27 Z531 27),Z3563,(R Z7251 u98 98),(R u27 Z531 27)⟩,⟨(R Z1200 u85 85),Z4504,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),Z5464,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2748 u85 85),(R (R (R Z6756 u4 4) u68 68) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z699,Z3760,Z7459,Z699⟩,⟨(R u27 Z1401 27),Z4732,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),Z5688,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2933 121),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4100,(R (R Z7769 u104 104) u108 108),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),Z5099,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2430,(R (R Z5971 u4 4) u68 68),Z2430,Z2430⟩,⟨(R u121 Z3143 121),(R Z6936 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3206 u94 94),(R Z6992 u98 98),(R u1 Z10 1)⟩,⟨Z910,Z4160,Z7793,Z910⟩,⟨(R Z1658 u94 94),Z5133,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2451,(R (R Z6006 u4 4) u68 68),Z2451,Z2451⟩⟩,⟨⟨(R u8 Z355 8),Z3375,(R Z7131 u98 98),(R u8 Z355 8)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4360,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1902 101),Z5328,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2632,(R Z6620 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R Z612 u68 68),Z3620,Z7308,(R Z612 u68 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4578,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5496,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2804,(R (R Z6778 u4 4) u68 68),Z2804,Z2804⟩⟩,⟨⟨Z749,Z3817,(R Z7540 u104 104),Z749⟩,⟨(R Z1496 u94 94),Z5014,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2345,Z5759,Z2345,Z2345⟩,⟨(R u57 Z2956 57),(R (R Z6869 u4 4) u68 68),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3258,(R Z7011 u104 104),(R u65 Z30 65)⟩,⟨Z935,Z4206,(R Z7811 u104 104),Z935⟩,⟨Z1786,Z5159,Z1786,Z1786⟩,⟨(R Z2484 u108 108),(R Z6072 u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z3439,(R Z7152 u108 108),(R u65 Z450 65)⟩,⟨Z1134,Z4416,Z1134,Z1134⟩,⟨(R u101 Z1941 101),Z5380,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2662,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z660,Z3670,(R Z7373 u104 104),Z660⟩,⟨(R u27 Z1364 27),Z4626,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2224,Z5589,Z2224,Z2224⟩,⟨Z2847,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z773,Z3861,Z7657,Z773⟩,⟨(R u30 Z1515 30),Z5064,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2375,Z5789,Z2375,Z2375⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6885,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3285 u56 56),Z7037,(R u1 Z99 1)⟩,⟨Z989,Z4264,Z989,Z989⟩,⟨Z1826,Z5185,Z1826,Z1826⟩,⟨Z2557,(R Z6318 u104 104),Z2557,Z2557⟩⟩,⟨⟨Z501,Z3508,Z7199,Z501⟩,⟨(R u21 Z1164 21),Z4472,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1998 101),Z5443,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2692 120),(R (R Z6742 u4 4) u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u30 Z681 30),Z3739,(R Z7427 u108 108),(R u30 Z681 30)⟩,⟨(R u91 Z1388 91),Z4676,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2240,Z5670,Z2240,Z2240⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z6827 u4 4) u68 68),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u8 Z797 8),Z4052,(R (R Z7742 u98 98) u104 104),(R u8 Z797 8)⟩,⟨(R u27 Z1565 27),Z5085,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,(R (R Z5956 u4 4) u68 68),Z2406,Z2406⟩,⟨(R Z3103 u108 108),Z6916,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨Z290,(R u120 Z3304 120),Z7078,Z290⟩,⟨Z1037,Z4316,Z1037,Z1037⟩,⟨(R u37 Z1882 37),Z5255,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2589,(R (R Z6538 u98 98) u104 104),Z2589,Z2589⟩⟩,⟨⟨(R u91 Z548 91),Z3570,(R Z7257 u104 104),(R u91 Z548 91)⟩,⟨Z1206,Z4516,Z1206,Z1206⟩,⟨Z2117,Z5468,Z2117,Z2117⟩,⟨(R Z2774 u56 56),(R (R Z6760 u4 4) u68 68),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z706,Z3775,(R Z7465 u104 104),Z706⟩,⟨(R u91 Z1421 91),Z4911,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z5693,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),(R (R Z6853 u4 4) u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4120,(R Z7773 u104 104),(R Z829 u72 72)⟩,⟨(R u30 Z1620 30),Z5106,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2434,(R (R Z5975 u4 4) u68 68),Z2434,Z2434⟩,⟨Z3155,Z6941,Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3210 u94 94),(R Z6997 u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z920,Z4168,(R (R Z7798 u104 104) u108 108),Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5138,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2455,(R (R Z6012 u4 4) u68 68),Z2455,Z2455⟩⟩,⟨⟨(R u8 Z362 8),Z3382,(R Z7137 u104 104),(R u8 Z362 8)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4372,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1906 37),Z5342,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2642,Z6656,Z2642,Z2642⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3637,(R Z7335 u104 104),(R (R Z616 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4586,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2175,Z5507,Z2175,Z2175⟩,⟨(R Z2827 u56 56),(R (R Z6784 u4 4) u68 68),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z753,Z3823,Z7556,Z753⟩,⟨(R u30 Z1503 30),Z5020,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2353,Z5767,Z2353,Z2353⟩,⟨(R u121 Z2976 121),(R (R Z6873 u4 4) u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,(R Z7015 u104 104),(R u65 Z34 65)⟩,⟨(R u27 Z945 27),Z4220,(R Z7818 u108 108),(R u27 Z945 27)⟩,⟨Z1799,Z5165,Z1799,Z1799⟩,⟨(R u57 Z2490 57),Z6092,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z472,Z3446,Z7162,Z472⟩,⟨(R (R Z1143 u85 85) u94 94),Z4428,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u37 Z1960 37),Z5403,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2672 u56 56),(R (R Z6728 u4 4) u68 68),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z669,Z3692,(R Z7377 u108 108),Z669⟩,⟨(R u27 Z1372 27),Z4640,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2228,Z5601,Z2228,Z2228⟩,⟨(R u120 Z2887 120),(R (R Z6802 u4 4) u68 68),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u8 Z779 8),Z3866,(R Z7663 u104 104),(R u8 Z779 8)⟩,⟨(R u30 Z1519 30),Z5068,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2379,Z5800,Z2379,Z2379⟩,⟨Z3052,(R Z6893 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3291,(R Z7045 u104 104),(R u65 Z125 65)⟩,⟨(R Z1012 u4 4),Z4278,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1835,Z5196,Z1835,Z1835⟩,⟨Z2562,Z6332,Z2562,Z2562⟩⟩,⟨⟨Z508,Z3515,(R Z7228 u98 98),Z508⟩,⟨Z1184,Z4480,Z1184,Z1184⟩,⟨Z2016,Z5448,Z2016,Z2016⟩,⟨(R u37 Z2703 37),(R (R Z6746 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u30 Z685 30),Z3746,(R (R Z7445 u98 98) u104 104),(R u30 Z685 30)⟩,⟨(R u91 Z1393 91),Z4688,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2244,Z5675,Z2244,Z2244⟩,⟨(R u57 Z2917 57),(R (R (R (R Z6841 u4 4) u68 68) u98 98) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z807,Z4072,(R (R Z7746 u98 98) u104 104),Z807⟩,⟨(R u27 Z1572 27),Z5089,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2415,(R (R Z5960 u4 4) u68 68),Z2415,Z2415⟩,⟨(R u57 Z3112 57),(R Z6925 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),(R u120 Z3308 120),(R Z7087 u104 104),(R Z297 u72 72)⟩,⟨(R Z1041 u68 68),Z4328,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1889 101),Z5276,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2593 u98 98),(R Z6554 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u91 Z557 91),Z3577,(R Z7267 u104 104),(R u91 Z557 91)⟩,⟨(R u8 Z1215 8),Z4530,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2132,Z5473,Z2132,Z2132⟩,⟨Z2778,(R (R Z6764 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z715,Z3783,(R Z7473 u108 108),Z715⟩,⟨(R u91 Z1425 91),Z4957,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z5700,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2943 121),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4130,(R Z7778 u108 108),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1640,Z5113,Z1640,Z1640⟩,⟨Z2438,(R (R (R Z5990 u4 4) u68 68) u98 98),Z2438,Z2438⟩,⟨(R u30 Z3174 30),Z6947,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3233,Z7003,(R u65 Z22 65)⟩,⟨Z926,Z4180,(R Z7803 u104 104),Z926⟩,⟨Z1733,Z5148,Z1733,Z1733⟩,⟨Z2460,(R (R Z6020 u4 4) u68 68),Z2460,Z2460⟩⟩,⟨⟨(R u8 Z369 8),Z3417,Z7142,(R u8 Z369 8)⟩,⟨(R u30 Z1109 30),Z4388,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1910 37),Z5357,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2647,(R (R Z6714 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R Z639 u5 5),Z3644,(R (R Z7354 u98 98) u104 104),(R Z639 u5 5)⟩,⟨Z1331,Z4598,Z1331,Z1331⟩,⟨Z2207,Z5545,Z2207,Z2207⟩,⟨(R u120 Z2833 120),(R (R Z6788 u4 4) u68 68),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z759,Z3833,(R (R Z7644 u98 98) u104 104),Z759⟩,⟨(R u30 Z1507 30),Z5027,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2358,Z5774,Z2358,Z2358⟩,⟨(R u121 Z2980 121),(R (R Z6877 u4 4) u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3268,(R Z7021 u108 108),(R u1 Z42 1)⟩,⟨(R u91 Z970 91),Z4232,(R Z7826 u108 108),(R u91 Z970 91)⟩,⟨Z1814,Z5175,Z1814,Z1814⟩,⟨Z2537,Z6178,Z2537,Z2537⟩⟩,⟨⟨Z481,Z3463,Z7176,Z481⟩,⟨(R Z1147 u94 94),Z4444,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z1970 37),Z5410,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2680 120),(R (R Z6732 u4 4) u68 68),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z673,Z3712,Z7384,Z673⟩,⟨(R u91 Z1379 91),Z4652,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2232,Z5636,Z2232,Z2232⟩,⟨(R u120 Z2894 120),(R (R (R Z6819 u4 4) u68 68) u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u8 Z785 8),Z3880,Z7673,(R u8 Z785 8)⟩,⟨(R u30 Z1525 30),Z5073,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2385,Z5820,Z2385,Z2385⟩,⟨Z3074,Z6898,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3295 120),Z7056,(R u65 Z130 65)⟩,⟨Z1016,Z4288,Z1016,Z1016⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5215,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2567,Z6378,Z2567,Z2567⟩⟩,⟨⟨Z512,Z3522,Z7236,Z512⟩,⟨(R Z1196 u85 85),Z4490,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2032 u56 56),Z5457,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u101 Z2732 101),(R (R Z6750 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z689,Z3752,(R Z7450 u98 98),Z689⟩,⟨(R u27 Z1397 27),Z4704,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2281 37),Z5680,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2929 57),(R (R (R Z6845 u4 4) u68 68) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z815,Z4088,(R Z7755 u98 98),Z815⟩,⟨(R u91 Z1586 91),Z5093,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2420,(R (R Z5967 u4 4) u68 68),Z2420,Z2420⟩,⟨(R u121 Z3136 121),Z6929,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3321,Z7109,(R u8 Z309 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4340,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z5301,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2615,Z6588,Z2615,Z2615⟩⟩,⟨⟨Z584,Z3601,(R Z7271 u104 104),Z584⟩,⟨Z1232,Z4548,Z1232,Z1232⟩,⟨Z2139,Z5481,Z2139,Z2139⟩,⟨(R u120 Z2790 120),(R (R Z6770 u4 4) u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z722 u94 94),Z3789,(R Z7504 u104 104),(R Z722 u94 94)⟩,⟨(R u91 Z1429 91),Z4981,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,Z5714,Z2329,Z2329⟩,⟨(R u57 Z2947 57),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z883,Z4140,Z7783,Z883⟩,⟨Z1650,Z5119,Z1650,Z1650⟩,⟨Z2442,(R (R Z5994 u4 4) u68 68),Z2442,Z2442⟩,⟨Z3186,Z6955,Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3198,(R Z6974 u104 104),(R u1 Z6 1)⟩,⟨Z904,Z4152,Z7788,Z904⟩,⟨(R Z1655 u94 94),Z5129,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2448,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2448,Z2448⟩⟩,⟨⟨(R Z349 u72 72),Z3341,Z7115,(R Z349 u72 72)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4348,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1898 101),Z5321,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2626,(R Z6614 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R Z591 u4 4),Z3614,Z7301,(R Z591 u4 4)⟩,⟨(R u120 Z1242 120),Z4566,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5492,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2795 120),(R (R Z6775 u4 4) u68 68),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z737,Z3813,(R Z7525 u98 98),Z737⟩,⟨(R u21 Z1461 21),Z5010,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2339,Z5741,Z2339,Z2339⟩,⟨(R u57 Z2952 57),(R (R (R Z6866 u4 4) u68 68) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3247,Z7008,(R u65 Z27 65)⟩,⟨Z932,Z4196,(R Z7808 u104 104),Z932⟩,⟨Z1771,Z5155,Z1771,Z1771⟩,⟨Z2477,Z6044,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z434 65),Z3434,(R Z7149 u104 104),(R u65 Z434 65)⟩,⟨Z1114,Z4400,Z1114,Z1114⟩,⟨(R u37 Z1915 37),Z5376,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2656,(R (R (R Z6721 u4 4) u68 68) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z645,Z3665,Z7366,Z645⟩,⟨(R Z1356 u94 94),Z4616,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2220 u108 108),Z5576,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u120 Z2840 120),(R (R Z6794 u4 4) u68 68),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z768,Z3858,(R Z7652 u104 104),Z768⟩,⟨(R u30 Z1512 30),Z5058,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2370,Z5782,Z2370,Z2370⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6882 u4 4) u68 68),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3277,Z7031,(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z4252,Z7850,(R u91 Z980 91)⟩,⟨Z1821,Z5181,Z1821,Z1821⟩,⟨Z2551,Z6272,Z2551,Z2551⟩⟩,⟨⟨Z497,Z3491,(R Z7192 u98 98),Z497⟩,⟨(R u21 Z1152 21),Z4464,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1995 101),Z5434,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2688,(R (R Z6739 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨Z678,Z3722,Z7408,Z678⟩,⟨(R u91 Z1384 91),Z4668,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2237,Z5664,Z2237,Z2237⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6824 u4 4) u68 68),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u8 Z794 8),Z3888,(R Z7737 u98 98),(R u8 Z794 8)⟩,⟨(R u27 Z1559 27),Z5081,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,Z5854,Z2401,Z2401⟩,⟨Z3100,(R Z6909 u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z247,(R u120 Z3301 120),Z7070,Z247⟩,⟨Z1030,Z4304,Z1030,Z1030⟩,⟨(R u37 Z1878 37),Z5249,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2582,(R Z6534 u98 98),Z2582,Z2582⟩⟩,⟨⟨(R u91 Z541 91),Z3564,(R Z7252 u98 98),(R u91 Z541 91)⟩,⟨Z1201,Z4506,Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z5465,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2753,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z701,Z3762,(R Z7462 u104 104),Z701⟩,⟨(R u27 Z1402 27),Z4906,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2299,Z5690,Z2299,Z2299⟩,⟨(R u121 Z2934 121),(R (R Z6850 u4 4) u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4104,(R Z7770 u104 104),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z5100,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,(R (R Z5972 u4 4) u68 68),Z2431,Z2431⟩,⟨(R u121 Z3144 121),Z6937,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3207 u94 94),(R (R Z6993 u98 98) u104 104),(R u1 Z15 1)⟩,⟨Z911,Z4162,Z7794,Z911⟩,⟨Z1659,Z5135,Z1659,Z1659⟩,⟨Z2452,(R (R Z6007 u4 4) u68 68),Z2452,Z2452⟩⟩,⟨⟨(R u8 Z356 8),Z3376,(R Z7133 u98 98),(R u8 Z356 8)⟩,⟨(R u21 Z1101 21),Z4362,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1903 101),Z5330,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2633,(R Z6636 u108 108),Z2633,Z2633⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3632,(R Z7310 u98 98),(R (R Z613 u68 68) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4580,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u98 98),Z5497,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2806,(R (R Z6779 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨Z750,Z3818,(R Z7541 u104 104),Z750⟩,⟨(R (R Z1498 u85 85) u94 94),Z5015,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2348,Z5760,Z2348,Z2348⟩,⟨(R u121 Z2973 121),(R (R Z6870 u4 4) u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3259,(R Z7012 u104 104),(R u65 Z31 65)⟩,⟨Z936,Z4208,(R Z7812 u104 104),Z936⟩,⟨Z1787,Z5162,Z1787,Z1787⟩,⟨(R Z2485 u104 104),(R Z6076 u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z455,Z3441,(R Z7157 u108 108),Z455⟩,⟨Z1137,Z4420,Z1137,Z1137⟩,⟨(R (R Z1957 u98 98) u104 104),Z5381,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2663,(R (R Z6725 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z665,Z3689,(R Z7374 u104 104),Z665⟩,⟨(R u27 Z1365 27),Z4628,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2225,Z5591,Z2225,Z2225⟩,⟨Z2850,(R (R (R Z6799 u4 4) u68 68) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z775,Z3862,(R (R Z7660 u104 104) u108 108),Z775⟩,⟨(R u30 Z1516 30),Z5065,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2376,Z5793,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6889,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3286 u56 56),Z7038,(R u1 Z100 1)⟩,⟨Z1002,Z4268,Z1002,Z1002⟩,⟨Z1829,Z5190,Z1829,Z1829⟩,⟨Z2558,(R Z6320 u104 104),Z2558,Z2558⟩⟩,⟨⟨Z504,Z3509,Z7203,Z504⟩,⟨Z1173,Z4474,Z1173,Z1173⟩,⟨(R u101 Z1999 101),Z5444,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2693,(R (R Z6743 u4 4) u68 68),Z2693,Z2693⟩⟩,⟨⟨Z682,Z3742,Z7428,Z682⟩,⟨(R u91 Z1389 91),Z4682,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2241,Z5671,Z2241,Z2241⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z6828 u4 4) u68 68),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z800,Z4056,(R (R Z7743 u98 98) u104 104),Z800⟩,⟨(R u27 Z1566 27),Z5086,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2407,(R (R Z5957 u4 4) u68 68),Z2407,Z2407⟩,⟨Z3105,Z6917,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),(R u120 Z3305 120),Z7079,(R Z294 u72 72)⟩,⟨(R Z1038 u68 68),Z4320,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1883 37),Z5256,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2590 u98 98),(R (R Z6542 u98 98) u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u91 Z550 91),Z3572,Z7260,(R u91 Z550 91)⟩,⟨(R u8 Z1207 8),Z4520,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2126,Z5470,Z2126,Z2126⟩,⟨(R Z2775 u56 56),(R (R Z6761 u4 4) u68 68),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z708,Z3776,(R Z7466 u104 104),Z708⟩,⟨(R u91 Z1422 91),Z4912,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z5695,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),(R (R Z6854 u4 4) u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z830,Z4124,(R Z7774 u104 104),Z830⟩,⟨(R u30 Z1621 30),Z5108,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2435,(R (R Z5982 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3158,Z6942,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R Z6998 u98 98),(R u65 Z19 65)⟩,⟨Z921,Z4170,(R (R Z7799 u104 104) u108 108),Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5140,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2456,(R (R Z6014 u4 4) u68 68),Z2456,Z2456⟩⟩,⟨⟨(R u8 Z363 8),Z3390,(R Z7138 u108 108),(R u8 Z363 8)⟩,⟨(R u21 Z1105 21),Z4376,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1907 37),Z5353,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2644,Z6702,Z2644,Z2644⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3639,Z7337,(R (R Z617 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4588,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,Z5508,Z2181,Z2181⟩,⟨(R Z2829 u56 56),(R (R (R Z6785 u4 4) u68 68) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z754,Z3824,Z7563,Z754⟩,⟨(R u30 Z1504 30),Z5021,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2354,Z5771,Z2354,Z2354⟩,⟨(R u121 Z2977 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z35,Z3264,(R Z7016 u108 108),Z35⟩,⟨(R u27 Z954 27),Z4224,(R Z7820 u108 108),(R u27 Z954 27)⟩,⟨Z1800,Z5169,Z1800,Z1800⟩,⟨(R u121 Z2516 121),Z6121,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z475,Z3447,Z7165,Z475⟩,⟨(R Z1144 u85 85),Z4432,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1961 37),Z5405,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2674 120),(R (R Z6729 u4 4) u68 68),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z670,Z3694,(R Z7378 u108 108),Z670⟩,⟨(R u27 Z1374 27),Z4644,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2229,Z5606,Z2229,Z2229⟩,⟨(R u120 Z2889 120),(R (R Z6803 u4 4) u68 68),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u8 Z782 8),Z3868,(R Z7664 u104 104),(R u8 Z782 8)⟩,⟨(R u30 Z1520 30),Z5070,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2380,Z5805,Z2380,Z2380⟩,⟨Z3063,Z6895,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z3292 120),Z7047,(R u65 Z126 65)⟩,⟨(R Z1013 u4 4),Z4280,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5206,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2563,(R Z6362 u98 98),Z2563,Z2563⟩⟩,⟨⟨Z509,Z3517,(R Z7230 u104 104),Z509⟩,⟨Z1193,Z4484,Z1193,Z1193⟩,⟨(R u8 Z2018 8),Z5451,(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6747 u4 4) u68 68),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z686,Z3747,(R (R Z7446 u98 98) u108 108),Z686⟩,⟨Z1394,Z4690,Z1394,Z1394⟩,⟨Z2245,Z5677,Z2245,Z2245⟩,⟨(R u57 Z2918 57),(R (R (R Z6842 u4 4) u68 68) u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z809,Z4076,(R (R Z7747 u98 98) u104 104),Z809⟩,⟨(R u91 Z1580 91),Z5090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2416,(R (R Z5962 u4 4) u68 68),Z2416,Z2416⟩,⟨(R u57 Z3117 57),Z6926,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z298,Z3309,Z7091,Z298⟩,⟨(R u21 Z1044 21),Z4330,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1890 101),Z5283,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2594,(R Z6570 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z565,Z3578,(R Z7268 u104 104),Z565⟩,⟨(R u8 Z1218 8),Z4532,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2135,Z5474,Z2135,Z2135⟩,⟨(R Z2779 u56 56),(R (R Z6765 u4 4) u68 68),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z718 u94 94),Z3784,Z7474,(R Z718 u94 94)⟩,⟨(R u91 Z1426 91),Z4958,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z5705,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2944 121),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4132,(R Z7780 u108 108),(R u65 Z859 65)⟩,⟨Z1641,Z5115,Z1641,Z1641⟩,⟨Z2439,(R (R (R Z5991 u4 4) u68 68) u98 98),Z2439,Z2439⟩,⟨(R u30 Z3176 30),(R Z6949 u98 98),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3234,Z7004,(R u65 Z23 65)⟩,⟨Z927,Z4182,(R Z7804 u104 104),Z927⟩,⟨Z1734,Z5150,Z1734,Z1734⟩,⟨Z2461,(R (R Z6022 u4 4) u68 68),Z2461,Z2461⟩⟩,⟨⟨(R u8 Z373 8),Z3418,(R (R Z7145 u104 104) u108 108),(R u8 Z373 8)⟩,⟨(R u30 Z1110 30),Z4392,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1911 37),Z5358,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2649,(R (R Z6715 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R Z640 u5 5),Z3645,(R Z7356 u98 98),(R Z640 u5 5)⟩,⟨Z1347,Z4600,Z1347,Z1347⟩,⟨Z2211,Z5550,Z2211,Z2211⟩,⟨(R u120 Z2834 120),(R (R Z6789 u4 4) u68 68),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z760,Z3835,(R (R Z7645 u98 98) u108 108),Z760⟩,⟨(R u30 Z1508 30),Z5029,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2359,Z5776,Z2359,Z2359⟩,⟨(R u121 Z2981 121),(R (R Z6878 u4 4) u68 68),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3270,Z7022,(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z4236,(R Z7831 u108 108),(R u91 Z971 91)⟩,⟨Z1817,Z5176,Z1817,Z1817⟩,⟨Z2541,(R Z6208 u108 108),Z2541,Z2541⟩⟩,⟨⟨Z482,Z3465,(R Z7178 u98 98),Z482⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z5425,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2682,(R (R Z6733 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨(R u30 Z674 30),Z3716,Z7387,(R u30 Z674 30)⟩,⟨(R u91 Z1380 91),Z4656,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2233,Z5641,Z2233,Z2233⟩,⟨(R u120 Z2896 120),(R (R Z6820 u4 4) u68 68),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u8 Z786 8),Z3881,Z7675,(R u8 Z786 8)⟩,⟨(R u30 Z1526 30),Z5074,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2388,Z5821,Z2388,Z2388⟩,⟨Z3075,Z6901,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3297,(R Z7060 u104 104),(R Z139 u68 68)⟩,⟨Z1019,Z4290,Z1019,Z1019⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5216,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2568,Z6398,Z2568,Z2568⟩⟩,⟨⟨(R u27 Z518 27),Z3524,(R Z7248 u98 98),(R u27 Z518 27)⟩,⟨(R Z1197 u85 85),Z4492,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2064,Z5461,Z2064,Z2064⟩,⟨(R u101 Z2734 101),(R (R Z6752 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u30 Z690 30),Z3754,(R Z7454 u108 108),(R u30 Z690 30)⟩,⟨(R u27 Z1398 27),Z4708,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z5684,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2930 121),(R (R (R Z6846 u4 4) u68 68) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z816,Z4092,(R Z7756 u98 98),Z816⟩,⟨(R u91 Z1590 91),Z5095,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2421,(R (R Z5968 u4 4) u68 68),Z2421,Z2421⟩,⟨(R u121 Z3137 121),Z6931,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3325,(R Z7110 u104 104),(R u8 Z310 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4342,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5310,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2616,Z6590,Z2616,Z2616⟩⟩,⟨⟨(R Z586 u4 4),Z3602,(R Z7272 u108 108),(R Z586 u4 4)⟩,⟨(R u120 Z1234 120),Z4552,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2140,Z5485,Z2140,Z2140⟩,⟨(R u120 Z2791 120),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R Z723 u94 94),Z3792,Z7506,(R Z723 u94 94)⟩,⟨(R u91 Z1430 91),Z4988,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2330,Z5715,Z2330,Z2330⟩,⟨(R u57 Z2948 57),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z894,Z4142,Z7784,Z894⟩,⟨Z1651,Z5121,Z1651,Z1651⟩,⟨Z2443,(R (R Z5996 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3187,Z6956,Z3187,Z3187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3201,Z6976,(R u1 Z7 1)⟩,⟨Z906,Z4154,Z7789,Z906⟩,⟨(R Z1656 u94 94),Z5131,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2449,(R (R (R Z6002 u4 4) u68 68) u108 108),Z2449,Z2449⟩⟩,⟨⟨(R Z350 u72 72),Z3372,(R Z7128 u98 98),(R Z350 u72 72)⟩,⟨(R u21 Z1098 21),Z4352,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1899 101),Z5322,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2627,(R Z6616 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z592,Z3616,Z7303,Z592⟩,⟨(R u120 Z1245 120),Z4568,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5493,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2797,(R (R Z6776 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨Z739,Z3814,(R Z7529 u98 98),Z739⟩,⟨(R (R Z1494 u85 85) u94 94),Z5012,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2341,Z5745,Z2341,Z2341⟩,⟨(R u57 Z2954 57),(R (R (R Z6867 u4 4) u68 68) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3251,(R (R Z7009 u104 104) u108 108),(R u65 Z28 65)⟩,⟨Z933,Z4200,(R Z7809 u104 104),Z933⟩,⟨Z1773,Z5156,Z1773,Z1773⟩,⟨(R (R Z2482 u104 104) u108 108),Z6046,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3436,(R Z7150 u104 104),(R u65 Z437 65)⟩,⟨(R u30 Z1115 30),Z4404,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z1939 101),Z5377,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2657,(R (R Z6722 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨Z647,Z3666,(R Z7371 u104 104),Z647⟩,⟨Z1357,Z4620,Z1357,Z1357⟩,⟨(R Z2221 u108 108),Z5587,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u120 Z2841 120),(R (R (R Z6796 u4 4) u68 68) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z770,Z3859,(R Z7653 u108 108),Z770⟩,⟨(R u30 Z1513 30),Z5061,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2371,Z5787,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6883 u4 4) u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3280,Z7032,(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4256,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1823,Z5182,Z1823,Z1823⟩,⟨Z2553,Z6276,Z2553,Z2553⟩⟩,⟨⟨Z498,Z3495,(R Z7194 u104 104),Z498⟩,⟨Z1155,Z4468,Z1155,Z1155⟩,⟨(R u101 Z1996 101),Z5436,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2690 120),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u30 Z679 30),Z3726,(R Z7424 u98 98),(R u30 Z679 30)⟩,⟨(R u91 Z1385 91),Z4672,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2238,Z5665,Z2238,Z2238⟩,⟨(R u120 Z2907 120),(R (R Z6825 u4 4) u68 68),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u8 Z795 8),Z3890,(R Z7740 u98 98),(R u8 Z795 8)⟩,⟨(R u27 Z1560 27),Z5082,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,Z5860,Z2403,Z2403⟩,⟨(R Z3101 u108 108),(R Z6910 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3302,(R Z7074 u104 104),(R u8 Z261 8)⟩,⟨Z1033,Z4308,Z1033,Z1033⟩,⟨(R u37 Z1879 37),Z5250,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2585,(R Z6536 u98 98),Z2585,Z2585⟩⟩,⟨⟨(R u91 Z544 91),Z3568,(R Z7253 u98 98),(R u91 Z544 91)⟩,⟨Z1202,Z4508,Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z5466,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2758,(R (R Z6758 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨Z702,Z3763,(R Z7463 u104 104),Z702⟩,⟨(R u27 Z1403 27),Z4908,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),Z5691,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2935 121),(R (R Z6851 u4 4) u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4112,(R Z7771 u104 104),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z5101,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2432,(R (R Z5973 u4 4) u68 68),Z2432,Z2432⟩,⟨(R u121 Z3149 121),(R Z6938 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3208 u94 94),(R (R Z6994 u98 98) u108 108),(R u1 Z16 1)⟩,⟨Z914,Z4164,Z7795,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5136,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2453,(R (R Z6008 u4 4) u68 68),Z2453,Z2453⟩⟩,⟨⟨(R u8 Z357 8),Z3378,(R Z7134 u98 98),(R u8 Z357 8)⟩,⟨(R u21 Z1102 21),Z4364,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1904 101),Z5334,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2639,(R Z6640 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R Z614 u108 108),Z3633,(R Z7312 u104 104),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4582,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5498,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2817,(R (R Z6781 u4 4) u68 68),Z2817,Z2817⟩⟩,⟨⟨Z751,Z3820,(R Z7542 u104 104),Z751⟩,⟨(R u30 Z1501 30),Z5018,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2350,Z5761,Z2350,Z2350⟩,⟨(R u121 Z2974 121),(R (R Z6871 u4 4) u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3260,(R Z7013 u104 104),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4212,(R Z7815 u104 104),(R u27 Z941 27)⟩,⟨Z1788,Z5163,Z1788,Z1788⟩,⟨(R (R Z2486 u104 104) u108 108),Z6080,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z459,Z3443,Z7158,Z459⟩,⟨Z1140,Z4422,Z1140,Z1140⟩,⟨Z1958,Z5388,Z1958,Z1958⟩,⟨Z2667,(R (R Z6726 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z666,Z3690,(R Z7375 u104 104),Z666⟩,⟨(R u27 Z1367 27),Z4632,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2226,Z5592,Z2226,Z2226⟩,⟨Z2858,(R (R Z6800 u4 4) u68 68),Z2858,Z2858⟩⟩,⟨⟨Z776,Z3863,(R Z7661 u104 104),Z776⟩,⟨(R u30 Z1517 30),Z5066,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2377,Z5797,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6891 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3288 u56 56),Z7041,(R u1 Z101 1)⟩,⟨(R Z1010 u4 4),Z4272,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1830,Z5191,Z1830,Z1830⟩,⟨Z2560,(R Z6324 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z506,Z3510,(R Z7205 u98 98),Z506⟩,⟨Z1180,Z4476,Z1180,Z1180⟩,⟨(R u101 Z2000 101),Z5445,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2697,(R (R Z6744 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨(R u30 Z683 30),Z3743,Z7430,(R u30 Z683 30)⟩,⟨(R u91 Z1390 91),Z4684,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2242,Z5673,Z2242,Z2242⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R (R Z6839 u4 4) u68 68) u98 98),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z804,Z4060,(R (R Z7744 u98 98) u104 104),Z804⟩,⟨(R u27 Z1570 27),Z5087,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2411,(R (R Z5958 u4 4) u68 68),Z2411,Z2411⟩,⟨(R u57 Z3106 57),(R Z6922 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3306,Z7083,(R Z295 u72 72)⟩,⟨(R Z1039 u68 68),Z4322,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1885 37),Z5257,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2591 u98 98),(R (R Z6544 u98 98) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u91 Z554 91),Z3574,(R (R Z7265 u104 104) u108 108),(R u91 Z554 91)⟩,⟨(R u8 Z1209 8),Z4524,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2128,Z5471,Z2128,Z2128⟩,⟨(R Z2776 u56 56),(R (R Z6762 u4 4) u68 68),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z710,Z3778,(R Z7467 u104 104),Z710⟩,⟨(R u91 Z1423 91),Z4914,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z5696,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2941 121),(R (R Z6855 u4 4) u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4126,(R Z7775 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u30 Z1622 30),Z5109,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2436,(R (R Z5984 u4 4) u68 68),Z2436,Z2436⟩,⟨Z3172,Z6943,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3219,(R Z6999 u98 98),(R u65 Z20 65)⟩,⟨Z922,Z4172,(R (R Z7800 u104 104) u108 108),Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5143,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2458,(R (R Z6016 u4 4) u68 68),Z2458,Z2458⟩⟩,⟨⟨(R u8 Z367 8),Z3412,Z7139,(R u8 Z367 8)⟩,⟨(R u30 Z1106 30),Z4380,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1908 37),Z5354,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2645,Z6704,Z2645,Z2645⟩⟩,⟨⟨Z618,Z3641,Z7338,Z618⟩,⟨Z1307,Z4592,Z1307,Z1307⟩,⟨Z2193,Z5525,Z2193,Z2193⟩,⟨(R Z2830 u56 56),(R (R (R Z6786 u4 4) u68 68) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z755,Z3825,Z7565,Z755⟩,⟨(R u30 Z1505 30),Z5022,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2355,Z5772,Z2355,Z2355⟩,⟨(R u121 Z2978 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3265,(R Z7018 u108 108),(R u1 Z40 1)⟩,⟨(R u91 Z964 91),Z4228,(R Z7822 u108 108),(R u91 Z964 91)⟩,⟨Z1801,Z5171,Z1801,Z1801⟩,⟨(R u121 Z2525 121),(R Z6138 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z478,Z3449,Z7167,Z478⟩,⟨(R (R Z1145 u85 85) u94 94),Z4436,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u37 Z1962 37),Z5406,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2678 120),(R (R Z6730 u4 4) u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z671,Z3696,(R Z7382 u108 108),Z671⟩,⟨(R u27 Z1377 27),Z4648,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨(R u120 Z2890 120),(R (R Z6804 u4 4) u68 68),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z783,Z3874,(R Z7665 u104 104),Z783⟩,⟨(R u30 Z1521 30),Z5071,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2381,Z5814,Z2381,Z2381⟩,⟨Z3069,Z6896,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3293,Z7049,(R u65 Z127 65)⟩,⟨(R Z1014 u4 4),Z4284,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5211,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2564,(R Z6364 u98 98),Z2564,Z2564⟩⟩,⟨⟨Z510,Z3519,Z7232,Z510⟩,⟨Z1194,Z4486,Z1194,Z1194⟩,⟨(R u8 Z2020 8),Z5452,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6748 u4 4) u68 68),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u30 Z687 30),Z3749,(R Z7448 u98 98),(R u30 Z687 30)⟩,⟨(R u27 Z1395 27),Z4692,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z5678,Z2276,Z2276⟩,⟨(R u57 Z2926 57),(R (R (R Z6843 u4 4) u68 68) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z810,Z4080,(R (R Z7751 u98 98) u108 108),Z810⟩,⟨(R u91 Z1584 91),Z5091,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2417,(R (R Z5965 u4 4) u68 68),Z2417,Z2417⟩,⟨(R u57 Z3118 57),Z6927,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z300,(R u120 Z3310 120),Z7092,Z300⟩,⟨(R u21 Z1055 21),Z4332,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1891 101),Z5290,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2600,Z6578,Z2600,Z2600⟩⟩,⟨⟨Z572,Z3579,(R Z7269 u104 104),Z572⟩,⟨Z1229,Z4536,Z1229,Z1229⟩,⟨Z2137,Z5478,Z2137,Z2137⟩,⟨(R u120 Z2781 120),(R (R Z6767 u4 4) u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z720 u94 94),Z3786,(R Z7502 u98 98),(R Z720 u94 94)⟩,⟨(R u91 Z1427 91),Z4959,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),Z5706,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2945 121),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4134,(R Z7781 u108 108),(R u65 Z866 65)⟩,⟨Z1642,Z5116,Z1642,Z1642⟩,⟨Z2440,(R (R (R Z5992 u4 4) u68 68) u98 98),Z2440,Z2440⟩,⟨(R u30 Z3178 30),(R Z6951 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3236,Z7005,(R u65 Z24 65)⟩,⟨Z929,Z4184,(R Z7805 u104 104),Z929⟩,⟨Z1735,Z5151,Z1735,Z1735⟩,⟨Z2464,(R (R Z6026 u4 4) u68 68),Z2464,Z2464⟩⟩,⟨⟨Z406,Z3420,(R Z7146 u104 104),Z406⟩,⟨Z1111,Z4394,Z1111,Z1111⟩,⟨(R u37 Z1912 37),Z5360,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2650,(R (R Z6716 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨(R Z642 u5 5),Z3649,(R Z7358 u98 98),(R Z642 u5 5)⟩,⟨Z1353,Z4604,Z1353,Z1353⟩,⟨Z2214,Z5552,Z2214,Z2214⟩,⟨(R u120 Z2836 120),(R (R Z6790 u4 4) u68 68),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z761,Z3837,(R Z7646 u98 98),Z761⟩,⟨(R u30 Z1509 30),Z5033,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2367,Z5777,Z2367,Z2367⟩,⟨(R u121 Z2982 121),(R (R Z6879 u4 4) u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3271,Z7023,(R u1 Z44 1)⟩,⟨(R u91 Z973 91),Z4244,Z7835,(R u91 Z973 91)⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨Z2544,Z6238,Z2544,Z2544⟩⟩,⟨⟨Z484,Z3469,(R Z7180 u104 104),Z484⟩,⟨(R u21 Z1149 21),Z4448,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1972 37),Z5428,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2684 120),(R (R Z6734 u4 4) u68 68),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z675,Z3718,Z7399,Z675⟩,⟨(R u91 Z1381 91),Z4662,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2234,Z5656,Z2234,Z2234⟩,⟨(R u120 Z2898 120),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z787,Z3882,Z7680,Z787⟩,⟨Z1553,Z5076,Z1553,Z1553⟩,⟨Z2389,Z5841,Z2389,Z2389⟩,⟨Z3076,Z6902,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R u120 Z3298 120),Z7062,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1022,Z4292,Z1022,Z1022⟩,⟨(R u37 Z1873 37),Z5219,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2574,(R Z6454 u98 98),Z2574,Z2574⟩⟩,⟨⟨(R u27 Z520 27),Z3525,(R (R Z7249 u98 98) u104 104),(R u27 Z520 27)⟩,⟨(R Z1198 u85 85),Z4496,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2067 57),Z5462,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2738 101),(R (R (R Z6754 u4 4) u68 68) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u30 Z691 30),Z3756,Z7455,(R u30 Z691 30)⟩,⟨(R u27 Z1399 27),Z4724,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z5686,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2931 121),(R (R (R Z6847 u4 4) u68 68) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z819,Z4096,(R Z7759 u98 98),Z819⟩,⟨(R u91 Z1591 91),Z5096,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,(R (R Z5969 u4 4) u68 68),Z2427,Z2427⟩,⟨(R u121 Z3138 121),Z6932,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3326,Z7112,(R Z326 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4343,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5312,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2618,Z6592,Z2618,Z2618⟩⟩,⟨⟨(R Z587 u4 4),Z3603,(R Z7277 u108 108),(R Z587 u4 4)⟩,⟨(R u120 Z1236 120),Z4556,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2143,Z5487,Z2143,Z2143⟩,⟨(R u120 Z2792 120),(R (R (R Z6772 u4 4) u68 68) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z724,Z3799,Z7509,Z724⟩,⟨Z1446,Z4992,Z1446,Z1446⟩,⟨Z2332,Z5716,Z2332,Z2332⟩,⟨(R u57 Z2949 57),(R (R (R Z6863 u4 4) u68 68) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z896,Z4144,Z7785,Z896⟩,⟨Z1652,Z5126,Z1652,Z1652⟩,⟨Z2444,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2444,Z2444⟩,⟨Z3192,Z6958,Z3192,Z3192⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41109 ok41109)
