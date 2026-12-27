import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s27409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961363914776) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 9371783757939645825076) (lf 6912598055) (lf 6912598055)) (node (lf 12101424440460528091144) (lf 120955809267726) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16980582645) (lf 8191291225207982391364) (lf 16980582645) (lf 16980582645))) (node (node (lf 1206980094170578948) (lf 138550545711156) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318524477583) (lf 6051171642093026263048) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150857) (lf 7674728324857902694426) (lf 14430150857) (lf 14430150857)) (lf 70927023808609)) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 108860778528776) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 120957285662756) (lf 140202833862815) (lf 140202833862815)) (lf 3244321)) (node (node (lf 8191210140077751713934) (lf 1080973872335487006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 114358605185036) (lf 12953575611) (lf 12953575611)) (node (lf 7315742819) (lf 122059750096976) (lf 7315742819) (lf 7315742819)) (lf 3178845))) (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 9371810782835944980538) (lf 31339370061833) (lf 31339370061833)) (node (lf 1958097) (lf 8781532962685419290638) (lf 1958097) (lf 1958097)) (node (lf 8523849851) (lf 8191291226307494019142) (lf 8523849851) (lf 8523849851))) (node (node (lf 1204243) (lf 16107765832) (lf 1204243) (lf 1204243)) (node (lf 1369121227842879528) (lf 8191047997842755108872) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950489) (lf 8707863086577828479002) (lf 16711950489) (lf 16711950489)) (lf 141303956250817)) (node (node (lf 51131384602653) (lf 7084360458003596869660) (lf 51131384602653) (lf 51131384602653)) (node (lf 137451571470490) (lf 129751499767816) (lf 137451571470490) (lf 137451571470490)) (node (lf 15101321425) (lf 7674728330355460833316) (lf 15101321425) (lf 15101321425)) (lf 3522869)) (node (node (lf 123705863954589) (lf 1080980470076440616) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737953509409) (lf 8781496932788888633356) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104396091565) (lf 2097280) (lf 139104396091565) (lf 139104396091565)) (lf 3424613))) (node (node (node (lf 1105927) (lf 95668786282536) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1117024661869101120) (lf 1417261) (lf 1417261)) (node (lf 131956429430984) (lf 87971265249306) (lf 131956429430984) (lf 131956429430984)) (node (lf 114852675792889672658419772) (lf 8781641085360360095824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 16107962464) (lf 5838675991) (lf 5838675991)) (node (lf 1080969475564880044) (lf 7231862342004387381256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 51133398294557) (lf 1310752) (lf 51133398294557) (lf 51133398294557)) (lf 3260681)) (node (node (lf 846764701413228684) (lf 8412670146501176623132) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221912093) (lf 6493947545257412608012) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778806307) (lf 8781650068370359042084) (lf 6778806307) (lf 6778806307)) (lf 3178821)) (node (node (lf 24741763391523) (lf 8265006130714777223212) (lf 24741763391523) (lf 24741763391523)) (node (lf 141300197695649) (lf 120955675049996) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507192107185) (lf 8191291214212866113584) (lf 132507192107185) (lf 132507192107185)) (lf 3285391))) (node (node (node (lf 9740205152082650513412) (lf 125355869110316) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 1135043461646352504) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 122056126218266) (lf 14832804051) (lf 14832804051)) (node (lf 9445872510601273245884) (lf 8781713150650979549278) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101715631349897) (lf 9371954879332323426328) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515671) (lf 140746616209416) (lf 1515671) (lf 1515671)) (node (lf 138553499295900) (lf 108862389141536) (lf 138553499295900) (lf 138553499295900)) (lf 3227925)) (node (node (lf 86441664369572614550798358) (lf 9371972895929856196636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971885) (lf 8781370831999322030092) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079493) (lf 130854501072956) (lf 134706081079493) (lf 134706081079493)) (lf 3293515)) (node (node (lf 125906229469349) (lf 1144046258291195948) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554284229) (lf 8707556835206096961550) (lf 125358554284229) (lf 125358554284229)) (node (lf 2056437) (lf 8117459208518689669180) (lf 2056437) (lf 2056437)) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 92369446043676) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 9371810779537410097204) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 130851414065166) (lf 14027399367) (lf 14027399367)) (node (lf 16980549861) (lf 8191345268403510935620) (lf 16980549861) (lf 16980549861))) (node (node (lf 94568470126724) (lf 123157785346106) (lf 94568470126724) (lf 94568470126724)) (node (lf 131403519221903) (lf 8117206978352254140424) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101255833) (lf 8707745992987516633114) (lf 15101255833) (lf 15101255833)) (lf 70926889590849)) (node (node (lf 51129505521691) (lf 7822194192156302082076) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 8191291192222633558024) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 130852890460196) (lf 70925010329693) (lf 70925010329693)) (lf 3522851)) (node (node (lf 53328528793625) (lf 9371954882630858309662) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 129751768203276) (lf 12819325103) (lf 12819325103)) (node (lf 13355992209000642732130) (lf 140751448047696) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3293533))) (node (node (node (lf 106501) (lf 94568603549726) (lf 106501) (lf 106501)) (node (lf 92919941079177) (lf 9150539925943575281722) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630351) (lf 114358739402766) (lf 1630351) (lf 1630351)) (node (lf 17114833147) (lf 120959567364166) (lf 17114833147) (lf 17114833147))) (node (node (lf 115459056910483) (lf 123159530176596) (lf 115459056910483) (lf 115459056910483)) (node (lf 97318524526761) (lf 6051252706886319079432) (lf 97318524526761) (lf 97318524526761)) (node (lf 1117015867253227672) (lf 140747824168986) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9482770506746634698944)) (node (node (lf 51131384569869) (lf 7822257242551085383708) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 9445804897225986129928) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821469) (lf 8781532974780047196196) (lf 17248821469) (lf 17248821469)) (lf 3522871)) (node (node (lf 123708011454621) (lf 1117024660258488360) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268019740704) (lf 8191237151226128269324) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131957302001836) (lf 103365904662576) (lf 131957302001836) (lf 131957302001836)) (lf 3424615))) (node (node (node (lf 2617368583) (lf 123156577386536) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 8412724220483030745172) (lf 33538393350157) (lf 33538393350157)) (node (lf 102157552558725185994768402) (lf 7231862351899992031258) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139105067180253) (lf 130855843250256) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 16107995236) (lf 14429642899) (lf 14429642899)) (node (lf 4094074917) (lf 90169080578056) (lf 4094074917) (lf 4094074917)) (node (lf 68725718556701) (lf 7674638256163890004000) (lf 68725718556701) (lf 68725718556701)) (lf 3244301)) (node (node (lf 990895282853224588) (lf 8265105201110486532124) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570810925) (lf 8117261023746805940236) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789603) (lf 103365904662576) (lf 15369789603) (lf 15369789603)) (lf 3293509)) (node (node (lf 55528357437477) (lf 1080973873275011116) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595545760) (lf 122055186694156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419347153) (lf 120958090969136) (lf 141303419347153) (lf 141303419347153)) (lf 3359091))) (node (node (node (lf 110511187370117) (lf 139649520484396) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884109) (lf 5903588682303826657288) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416773) (lf 7231916395095520575514) (lf 16443416773) (lf 16443416773)) (lf 141304358887647)) (node (node (lf 828750302635278472) (lf 8412426952121298173980) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 104465954029718) (lf 96766150443016) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332690034719) (lf 8781587015776552484896) (lf 53332690034719) (lf 53332690034719)) (lf 3375385)) (node (node (lf 122606352326811) (lf 9298275991627431346204) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697948) (lf 6936714439023520940044) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008066820260004) (lf 122058944790596) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244369)) (node (node (lf 125906229436549) (lf 8265006131814288850990) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358554259588) (lf 87970459942926) (lf 125358554259588) (lf 125358554259588)) (node (lf 2056403) (lf 120958896275516) (lf 2056403) (lf 2056403)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 1117024661063794740) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 8707655914397899292686) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443416757) (lf 9445723865418042146884) (lf 16443416757) (lf 16443416757))) (node (node (lf 94568470126724) (lf 138550948364346) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071961176731410574) (lf 8781289765007005958152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101239497) (lf 108861986488346) (lf 15101239497) (lf 15101239497)) (lf 141304359002361)) (node (node (lf 33537051025421) (lf 9150359765465805717532) (lf 33537051025421) (lf 33537051025421)) (node (lf 1414197357364871227) (lf 8191345235418162102280) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 70925010329633) (lf 8117360116132747804708) (lf 70925010329633) (lf 70925010329633)) (lf 3375401)) (node (node (lf 53330676293657) (lf 1080958479843557416) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 7305703363693911605260) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 130856648556636) (lf 68726792429613) (lf 68726792429613)) (lf 3277151))) (node (node (node (lf 565253) (lf 117658348077086) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 1117024661466447930) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978771065127054) (lf 9445723835731228196878) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2072701) (lf 8707863110767084290118) (lf 2072701) (lf 2072701))) (node (node (lf 5704491033) (lf 138552693194836) (lf 5704491033) (lf 5704491033)) (node (lf 132503030849705) (lf 7674566185375712411656) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869907) (lf 90170691190816) (lf 6241869907) (lf 6241869907)) (lf 3195139)) (node (node (lf 121506840682651) (lf 9150422815860589019164) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504349) (lf 78074720927756) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474209) (lf 114360215797796) (lf 141302345474209) (lf 141302345474209)) (lf 3522875)) (node (node (lf 8265006124671624773784) (lf 9372080988917983051816) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691323553) (lf 8191246158425383026700) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076833839) (lf 8191237171017337569328) (lf 61030076833839) (lf 61030076833839)) (lf 3441003))) (node (node (node (lf 11208302727) (lf 95669054717996) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 1135039061720793172) (lf 59927477723173) (lf 59927477723173)) (node (lf 117661972979858) (lf 90170288537626) (lf 117661972979858) (lf 117661972979858)) (node (lf 141304224522429) (lf 9445732885811436437596) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7895918115861830975622) (lf 16644964472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675520925860) (lf 107761266884616) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12839492372788973043740) (lf 103364830920736) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3162383)) (node (node (lf 18144022421519) (lf 8412724189696705167388) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472891) (lf 8781343810401557757964) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520133) (lf 120958090969136) (lf 59930162520133) (lf 59930162520133)) (lf 3227975)) (node (node (lf 88255274414894044026257412) (lf 9371909854331165917228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 130851279847436) (lf 565315) (lf 565315)) (node (lf 1153054011731837136) (lf 129754184122416) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3375481))) (node (node (node (lf 900812293645844612) (lf 16107552814) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877965025420) (lf 8117197971152999383048) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1540282755446358038) (lf 96767358402586) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1153061709118554302)) (node (node (lf 85232590957988797898440714) (lf 9371657643955939688476) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 103363220307976) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451415) (lf 129753110380576) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 122608365609119) (lf 9150341752166807830558) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592287) (lf 8117306059743079727116) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 140750642741316) (lf 1892455) (lf 1892455)) (lf 3162451)) (node (node (lf 8412526037914533249156) (lf 1135039059170656302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 7305649321597894688782) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8389599349) (lf 129754989428796) (lf 8389599349) (lf 8389599349)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 7896071256936496496698) (lf 26940786663433) (lf 26940786663433)) (node (lf 876635) (lf 7305793436785970806798) (lf 876635) (lf 876635)) (node (lf 206716776947768) (lf 129755526299716) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 1215997190170861578) (lf 16107700288) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 26941189365801) (lf 6936669400828223897608) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295834777) (lf 8191345245313766752282) (lf 14295834777) (lf 14295834777)) (lf 141304358772929)) (node (node (lf 4093911069) (lf 9150368772665060474908) (lf 4093911069) (lf 4093911069)) (node (lf 138001394393243) (lf 9445723832432693313544) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010214945) (lf 7305757420083579682852) (lf 70925010214945) (lf 70925010214945)) (lf 3178801)) (node (node (lf 10625756967207516225564) (lf 1080966176425066536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862583857) (lf 8707655913298387664908) (lf 70922862583857) (lf 70922862583857)) (node (lf 13429788191944845590572) (lf 130856782774366) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 136350046027806) (lf 13221568645) (lf 13221568645)) (node (lf 792726454291169416) (lf 1080987068756918336) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 22549241928) (lf 129751902421006) (lf 22549241928) (lf 22549241928)) (node (lf 70926889361469) (lf 130855172161606) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10182981059645284696068) (lf 138552827412566) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 132504104607913) (lf 9445453616455050592264) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 107762877497376) (lf 6376087579) (lf 6376087579)) (lf 3383707)) (node (node (lf 103914654638221) (lf 8265042150715703230492) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 8190993956846249820172) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345375905) (lf 8707854084876131860516) (lf 141302345375905) (lf 141302345375905)) (lf 3375425)) (node (node (lf 1306097770557636643) (lf 9297969755648862617644) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 141300197728433) (lf 8117504218126684389388) (lf 141300197728433) (lf 141300197728433)) (node (lf 1648378493627318318) (lf 8191246178216592326704) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3309933))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9298185957018279116896) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327672045637) (lf 107762474844186) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445872513900345131196) (lf 9445804943405474496604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450345598984) (lf 9371720692151699734552) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516153) (lf 122054918258696) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 7674728328156437577760) (lf 139103053717661) (lf 139103053717661)) (lf 3293455)) (node (node (lf 52228882915351) (lf 9371954881531346681884) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472885) (lf 8117288045344570212364) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604253569890156580) (lf 107764756545596) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457353)) (node (node (lf 99517413531813) (lf 8486529189186280128556) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 6051225688587089690638) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153054011731607728) (lf 8117450201319434911804) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3473785))) (node (node (node (lf 106507) (lf 105565196386356) (lf 106507) (lf 106507)) (node (lf 34637904994319) (lf 8781280757807751200776) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134471) (lf 8117414153830718210074) (lf 14430134471) (lf 14430134471)) (lf 2105473)) (node (node (lf 86871888846994) (lf 7822176177757792567324) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526453) (lf 8707745983091911983112) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932669026390) (lf 103365099356196) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3408159)) (node (node (lf 8191075032088930599054) (lf 9371720695450234617886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 96766418878476) (lf 8523341883) (lf 8523341883)) (node (lf 130857387704518) (lf 129755660517446) (lf 130857387704518) (lf 130857387704518)) (lf 3424599)) (node (node (lf 2751782947) (lf 7896044232040197341236) (lf 2751782947) (lf 2751782947)) (node (lf 44535120453701) (lf 103363622961166) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389566565) (lf 108864805060676) (lf 8389566565) (lf 8389566565)) (lf 1966091))))) (node (node (node (node (node (lf 286725) (lf 16107372568) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 8265006135112823734324) (lf 11342766243) (lf 11342766243)) (node (lf 1477224663142154248) (lf 122055320911886) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16712114405) (lf 114362363281476) (lf 16712114405) (lf 16712114405))) (node (node (lf 1206988890263601156) (lf 105565599039546) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403519221927) (lf 78074452492296) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711868629) (lf 8117450182627737239578) (lf 16711868629) (lf 16711868629)) (lf 70927023808577)) (node (node (lf 2214830107) (lf 6862963500321660567580) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 8707754990291166740488) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621446814) (lf 122056797306916) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3277089)) (node (node (lf 1318945) (lf 1080980469405351966) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 120955675049996) (lf 12953575599) (lf 12953575599)) (node (lf 8255283307) (lf 1704016) (lf 8255283307) (lf 8255283307)) (lf 3195229))) (node (node (node (lf 73733) (lf 138548935098396) (lf 73733) (lf 73733)) (node (lf 10920724719606218145828) (lf 1080973874214535226) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712271) (lf 7674737325460087685134) (lf 1712271) (lf 1712271)) (node (lf 8389615675) (lf 114362497499206) (lf 8389615675) (lf 8389615675))) (node (node (lf 221203) (lf 136352864600136) (lf 221203) (lf 221203)) (node (lf 1369129474381430828) (lf 84671522357256) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711753881) (lf 9445732849527552720922) (lf 16711753881) (lf 16711753881)) (lf 141303419248833)) (node (node (lf 4093878285) (lf 9371756723147742019612) (lf 4093878285) (lf 4093878285)) (node (lf 137451705688218) (lf 130851011411976) (lf 137451705688218) (lf 137451705688218)) (node (lf 17248821471) (lf 8117450188125295378468) (lf 17248821471) (lf 17248821471)) (lf 3359031)) (node (node (lf 106113677910169) (lf 1080987067146305576) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 7305793435686459179020) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127590573) (lf 140753327095916) (lf 139104127590573) (lf 139104127590573)) (lf 3457381))) (node (node (node (lf 1006706695) (lf 102265856147496) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350181) (lf 1135039060378615872) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 90170288537626) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658288700) (lf 9445723872015111913552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838725143) (lf 136354475212896) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880040) (lf 7674584199774221926408) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057749) (lf 129753110380576) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 990879889489084556) (lf 1080980469271134236) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311917) (lf 7231817308207136849932) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181492323) (lf 9445732855025110859812) (lf 7181492323) (lf 7181492323)) (lf 3195205)) (node (node (lf 29139809902627) (lf 8412580083304722071596) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197630113) (lf 8707854071681992327180) (lf 141300197630113) (lf 141300197630113)) (node (lf 141303419363537) (lf 114361021104176) (lf 141303419363537) (lf 141303419363537)) (lf 3309935))) (node (node (node (lf 9740205152083657170950) (lf 16107536428) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 1144050660901109880) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916741) (lf 1261594) (lf 14295916741) (lf 14295916741)) (node (lf 70927023726687) (lf 130857722298476) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10805780617) (lf 1144046256949018648) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 7231916385199915925512) (lf 1564839) (lf 1564839)) (node (lf 138553297895580) (lf 9445624766435030515744) (lf 138553297895580) (lf 138553297895580)) (lf 3277077)) (node (node (lf 88521357615255) (lf 1117024659453181980) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971869) (lf 9445453618654073847820) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079461) (lf 108864805060676) (lf 134706081079461) (lf 134706081079461)) (lf 3342667)) (node (node (lf 125905424130181) (lf 9372062976718496792620) (lf 125905424130181) (lf 125905424130181)) (node (lf 116561655931012) (lf 6051252710184853962766) (lf 116561655931012) (lf 116561655931012)) (node (lf 2007267) (lf 108864268189756) (lf 2007267) (lf 2007267)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 1080987067951611956) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 140747018862606) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980549813) (lf 120959433146436) (lf 16980549813) (lf 16980549813))) (node (node (lf 10470137988) (lf 125356808634426) (lf 10470137988) (lf 10470137988)) (node (lf 855780697969049742) (lf 8190993954647226564616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711868617) (lf 8781532969282489057306) (lf 16711868617) (lf 16711868617)) (lf 70926889394241)) (node (node (lf 1946378253) (lf 8264916049926136627228) (lf 1946378253) (lf 1946378253)) (node (lf 16711622809) (lf 114358336749576) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 140748495257636) (lf 53332690051105) (lf 53332690051105)) (lf 3195173)) (node (node (lf 53330676293663) (lf 1117024659587399710) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 130851279847436) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 122060555403356) (lf 1941613) (lf 1941613)) (lf 3342685))) (node (node (node (lf 2483134469) (lf 95668115193886) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 9298113878533520130106) (lf 97318121824393) (lf 97318121824393)) (node (lf 1958111) (lf 120955809267726) (lf 1958111) (lf 1958111)) (node (lf 16980598971) (lf 8707854103567829532742) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946361875) (lf 125358553464916) (lf 1946361875) (lf 1946361875)) (node (lf 106114751783085) (lf 6493974564656153624584) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867253129368) (lf 8781713113267584204826) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9482770504547611443392)) (node (node (lf 85837127663781805736280076) (lf 8264979100320919928860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 5682236762817187397644) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304993) (lf 9445615761434799013924) (lf 15101304993) (lf 15101304993)) (lf 3359035)) (node (node (lf 123708011454617) (lf 1144046258022760488) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421873) (lf 107761535320076) (lf 106115691421873) (lf 106115691421873)) (node (lf 138554573168812) (lf 7305793455477668479024) (lf 138554573168812) (lf 138554573168812)) (lf 3457383))) (node (node (node (lf 4764852231) (lf 125355600674856) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 1080989269122383956) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 7674584209669826576410) (lf 14430150867) (lf 14430150867)) (node (lf 139105067049149) (lf 140751448047696) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10671546503) (lf 136354743648356) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966136868) (lf 8781388844198808289288) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12839492374438441861204) (lf 8117360113933724549152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260685)) (node (node (lf 1302559) (lf 1080981568782778396) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 8191048000041778364428) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 107763951239216) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 55528894308389) (lf 8265096202707324796972) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 8781650055176219508748) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419347121) (lf 8781641067768174051376) (lf 141303419347121) (lf 141303419347121)) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 105564793733166) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498580074636) (lf 76974940848136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364932) (lf 7305703371390492999706) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304358756543)) (node (node (lf 1269787) (lf 1080950782456741916) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 8781442887394336833544) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 9445669802431304302624) (lf 69825498701911) (lf 69825498701911)) (lf 3424537)) (node (node (lf 88521357582479) (lf 9372062967922403770396) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401632412) (lf 7231862344203410636812) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1062975421309026468) (lf 1605700) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260753)) (node (node (lf 6641602578041397330052) (lf 1080969475362652206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 90169483231246) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 8707854098070271393852) (lf 1859795) (lf 1859795)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1135039059573309492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 8781442890692871716878) (lf 13490495625) (lf 13490495625)) (node (lf 206716776947828) (lf 122058944790596) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 1171471) (lf 139650460008506) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 6051225685288554807304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711950549) (lf 8191291202118238208026) (lf 16711950549) (lf 16711950549)) (lf 141304359002305)) (node (node (lf 51129237069837) (lf 9297933718055750565916) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751533025091610) (lf 120955406614536) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 70925010313297) (lf 8191147092427720228900) (lf 70925010313297) (lf 70925010313297)) (lf 3408169)) (node (node (lf 10625612834976808796184) (lf 8264925063722461151272) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 8117360102938608271372) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517284) (lf 140752253354076) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222793) (lf 1135039059975962682) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712209) (lf 122055320911886) (lf 1712209) (lf 1712209)) (node (lf 68727732019261) (lf 8781650087062056714310) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5704687641) (lf 123159664394326) (lf 5704687641) (lf 5704687641)) (node (lf 132504104607919) (lf 8117288043145546956808) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255152219) (lf 9445471644047699640352) (lf 8255152219) (lf 8255152219)) (lf 3252619)) (node (node (lf 103914386186381) (lf 9297996768450533867548) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 6493893502061884063756) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821457) (lf 8781587017975575740452) (lf 17248821457) (lf 17248821457)) (lf 3195197)) (node (node (lf 1008911880453079196) (lf 6862999537914772619308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744817) (lf 108861046964236) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324271) (lf 107763951239216) (lf 69826438324271) (lf 69826438324271)) (lf 3178861))) (node (node (node (lf 13355786375) (lf 98967589650476) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1144046260975550548) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 8781388854094412939290) (lf 1744981) (lf 1744981)) (node (lf 139104664527069) (lf 129757136912476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253401) (lf 16913399932) (lf 1253401) (lf 1253401)) (node (lf 134153036562613) (lf 108860778528776) (lf 134153036562613) (lf 134153036562613)) (node (lf 12839492374438441811996) (lf 8707709967489032486944) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3211535)) (node (node (lf 34636831121423) (lf 1080987066340999196) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 87970325725196) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918533) (lf 122057602613296) (lf 64328745918533) (lf 64328745918533)) (lf 3293511)) (node (node (lf 88255274414894044227608580) (lf 1080987067414741036) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 581699) (lf 140746884644876) (lf 581699) (lf 581699)) (node (lf 1153054011731837104) (lf 130853695766576) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3408249))) (node (node (node (lf 7379454317793297612932) (lf 136351119769646) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488437388) (lf 8190984947447971807240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1540278906820018198) (lf 8707655920994969059354) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1153061709118423230)) (node (node (lf 87421711769747) (lf 6346436651858344083484) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 8781496930589865377800) (lf 3825541145) (lf 3825541145)) (node (lf 52232909938719) (lf 130852622024736) (lf 52232909938719) (lf 52232909938719)) (lf 3277083)) (node (node (lf 87421577519247) (lf 9297915704756752678942) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 8191093036038052151308) (lf 8523358271) (lf 8523358271)) (node (lf 61029808136231) (lf 120959567364166) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 8412526040113556504708) (lf 1144046258425413678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 8191093037137563779086) (lf 15503909063) (lf 15503909063)) (node (lf 8121131109) (lf 130854501072956) (lf 8121131109) (lf 8121131109)) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 8265006138411358617658) (lf 31339370061861) (lf 31339370061861)) (node (lf 1486246157188874250) (lf 8191237152325639897102) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 17249018101) (lf 130855037943876) (lf 17249018101) (lf 17249018101))) (node (node (lf 9961448981879698046982) (lf 138551351017536) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 7231817306008113594376) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852185) (lf 120956614574106) (lf 16711852185) (lf 16711852185)) (lf 141304224751857)) (node (node (lf 6241394717) (lf 9297942725255005323292) (lf 6241394717) (lf 6241394717)) (node (lf 104466222637210) (lf 122054918258696) (lf 104466222637210) (lf 104466222637210)) (node (lf 12987084341976450695200) (lf 103365099356196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211569)) (node (node (lf 10625756967207516225560) (lf 8265006128515753967656) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221944865) (lf 7231970430594467725324) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441399468076) (lf 140752387571806) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 9298167925027583557696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 22549364817) (lf 130851414065166) (lf 22549364817) (lf 22549364817)) (node (lf 68727329366109) (lf 140750776959046) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981059645553131524) (lf 139652339056726) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 864788446912544936) (lf 90169080578056) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107586587) (lf 108862389141536) (lf 6107586587) (lf 6107586587)) (lf 3178761)) (node (node (lf 121506840682637) (lf 1080973872201269276) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 78074720927756) (lf 35738221977645) (lf 35738221977645)) (node (lf 9445746397716005126304) (lf 8781641061171104284708) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440961)) (node (node (lf 11208532131) (lf 9371756731943835041836) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728417) (lf 114358605185036) (lf 141300197728417) (lf 141300197728417)) (node (lf 1648386740300103726) (lf 108863462883376) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 1117024664016584800) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241820741) (lf 108861986488346) (lf 6241820741) (lf 6241820741)) (node (lf 9445872513900345000124) (lf 129757271130206) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88520954929289) (lf 6862999526919656341528) (lf 88520954929289) (lf 88520954929289)) (node (lf 1396149973103722518) (lf 1114120) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 138553499295956) (lf 107762877497376) (lf 138553499295956) (lf 138553499295956)) (lf 3326223)) (node (node (lf 52228882915343) (lf 1080989265364287516) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557073053) (lf 8191075021639542636556) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681093) (lf 108864268189756) (lf 130307497681093) (lf 130307497681093)) (lf 3162443)) (node (node (lf 95119098552453) (lf 1080989266438029356) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868501719538221060) (lf 84671925010446) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1007699) (lf 8191237177614407335996) (lf 1007699) (lf 1007699)) (lf 3506553))) (node (node (node (lf 122891) (lf 109963242962996) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 9445363544462503018504) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967038103) (lf 103364428267546) (lf 14967038103) (lf 14967038103)) (lf 70927023841401)) (node (node (lf 102265185861787) (lf 8264898035527627112476) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416622761) (lf 9445615746041636225032) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357932669026334) (lf 107763145932836) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3440927)) (node (node (lf 8191210140627843104918) (lf 9297969747952281223198) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 103363488743436) (lf 4228243487) (lf 4228243487)) (node (lf 130857387704486) (lf 130855172161606) (lf 130857387704486) (lf 130857387704486)) (lf 3473751)) (node (node (lf 3154452519) (lf 8264979113515059462196) (lf 3154452519) (lf 3154452519)) (node (lf 40136939708425) (lf 107761669537806) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389566549) (lf 8781541999571487998020) (lf 8389566549) (lf 8389566549)) (lf 1966147))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 8486367063997741006900) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 1163278) (lf 13490512069) (lf 13490512069)) (node (lf 16712114389) (lf 8781587035567761784900) (lf 16712114389) (lf 16712114389))) (node (node (lf 1206988891270258698) (lf 109963645616186) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 105015240155279) (lf 7231763262812585050120) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150809) (lf 8191237158922709663770) (lf 14430150809) (lf 14430150809)) (lf 70927023611969)) (node (node (lf 18143888236557) (lf 7084324429206577840156) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 9445624753240890982408) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1343524) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 18144022470681) (lf 9150539910550412492830) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 122055186694156) (lf 12953575583) (lf 12953575583)) (node (lf 7449960547) (lf 129756331606096) (lf 7449960547) (lf 7449960547)) (lf 3244381))) (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218145800) (lf 9298059835337991585850) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1827015) (lf 108861181181966) (lf 1827015) (lf 1827015)) (node (lf 8523833435) (lf 8707800060372300988486) (lf 8523833435) (lf 8523833435))) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430824) (lf 8781343808202534502408) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227720) (lf 129752707727386) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 9482770506747171700960)) (node (node (lf 6241361933) (lf 7084387479601361141788) (lf 6241361933) (lf 6241361933)) (node (lf 1548349) (lf 140746616209416) (lf 1548349) (lf 1548349)) (node (lf 15101321377) (lf 8191237164420267802660) (lf 15101321377) (lf 15101321377)) (lf 3424567)) (node (node (lf 123708011454623) (lf 9298167911833444024360) (lf 123708011454623) (lf 123708011454623)) (node (lf 96716463925156082222497824) (lf 7674728317161321299980) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 138554573168868) (lf 140753461313646) (lf 138554573168868) (lf 138554573168868)) (lf 3359079))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 1144046259633373248) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 6493992588950267789338) (lf 5839167571) (lf 5839167571)) (node (lf 114852565098911132447113276) (lf 122059750096976) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671562903) (lf 138553498501216) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564863656) (lf 8117306057544056471560) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332555767837) (lf 130852622024736) (lf 53332555767837) (lf 53332555767837)) (lf 3178765)) (node (node (lf 990895282853224602) (lf 9150539909450900865052) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311901) (lf 7305604284502109274124) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913024035) (lf 130852890460196) (lf 6913024035) (lf 6913024035)) (lf 3227973)) (node (node (lf 55528088969251) (lf 1080969475228434476) (lf 55528088969251) (lf 55528088969251)) (node (lf 7121298999747529801888) (lf 8781641047976964751372) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141303419363505) (lf 8781587024572645507120) (lf 141303419363505) (lf 141303419363505)) (lf 3342703))) (node (node (node (lf 9740205152083657170948) (lf 136350985551916) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884133) (lf 1144052859924365436) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804037) (lf 129752707727386) (lf 14832804037) (lf 14832804037)) (node (lf 14093889002893577404478) (lf 140753327095916) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 12416458905) (lf 7895918118056491204636) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 7674638242969750470664) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 8191291205416773091360) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 88521357615247) (lf 1135039057962696732) (lf 88521357615247) (lf 88521357615247)) (node (lf 7084401006900703232156) (lf 90169349013516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497435301) (lf 114362363281476) (lf 130307497435301) (lf 130307497435301)) (lf 3178833)) (node (node (lf 99517413499013) (lf 7084360467899201519662) (lf 99517413499013) (lf 99517413499013)) (node (lf 125357748953220) (lf 7231844330904412749838) (lf 125357748953220) (lf 125357748953220)) (node (lf 2007251) (lf 8781541995173441486908) (lf 2007251) (lf 2007251)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 95667980976156) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 9298167918430513791028) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 7231916388498450808846) (lf 13490512009) (lf 13490512009)) (node (lf 16443547861) (lf 8707854102468317904964) (lf 16443547861) (lf 16443547861))) (node (node (lf 11543879812) (lf 16107651130) (lf 11543879812) (lf 11543879812)) (node (lf 1071961176731410598) (lf 78074452492296) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430052505) (lf 9445615755937240875034) (lf 14430052505) (lf 14430052505)) (lf 70926620958785)) (node (node (lf 4093878299) (lf 8412490002516081475612) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 8707800026287440527368) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 7231916400593078714404) (lf 70925010329681) (lf 70925010329681)) (lf 3227941)) (node (node (lf 35736342732825) (lf 1135039058096914462) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 140746884644876) (lf 17114325179) (lf 17114325179)) (node (lf 59930565189677) (lf 1802332) (lf 59930565189677) (lf 59930565189677)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 102265185058846) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222821) (lf 9298122885732774887482) (lf 101716705222821) (lf 101716705222821)) (node (lf 1826959) (lf 8707854072781503954958) (lf 1826959) (lf 1826959)) (node (lf 17114816699) (lf 9445723866517553774662) (lf 17114816699) (lf 17114816699))) (node (node (lf 5704458259) (lf 16107864148) (lf 5704458259) (lf 5704458259)) (node (lf 132503030849709) (lf 6936696422425988169736) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867118911640) (lf 90170691190816) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9482761497348356702400)) (node (node (lf 88521223397517) (lf 8412553052910864777244) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 5903597691702104670220) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474257) (lf 8117459195324550135844) (lf 141302345474257) (lf 141302345474257)) (lf 3391803)) (node (node (lf 864779649745649816) (lf 9298275998224501112872) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691421857) (lf 8707745985290935238668) (lf 106115691421857) (lf 106115691421857)) (node (lf 138554371768492) (lf 7674728336952530599984) (lf 138554371768492) (lf 138554371768492)) (lf 3506535))) (node (node (node (lf 9597689991) (lf 16107503656) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 9298185950421209350228) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 8117306067439661121562) (lf 14295916691) (lf 14295916691)) (node (lf 141304224653533) (lf 122060555403356) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429708439) (lf 138553766936676) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447589) (lf 96766150443016) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839366271999406669852) (lf 8191147090228696973344) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293453)) (node (node (lf 18144022454287) (lf 9150548916650155622428) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 84671790792716) (lf 106115557187765) (lf 106115557187765)) (node (lf 126459139874978) (lf 108863462883376) (lf 126459139874978) (lf 126459139874978)) (lf 3162439)) (node (node (lf 88255274414894044227608610) (lf 9298113870836938735660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9445602264933327044768) (lf 9445732841830971326476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057660081) (lf 122057602613296) (lf 132507057660081) (lf 132507057660081)) (lf 3473779))) (node (node (node (lf 756688309476966532) (lf 117659421818926) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877965025444) (lf 6493884492663606050824) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1761367) (lf 7674638252865355120666) (lf 1761367) (lf 1761367)) (lf 140203773386943)) (node (node (lf 32437673631771) (lf 9150296715071022415900) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 7231970428395444469768) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 120957017227296) (lf 53332690001951) (lf 53332690001951)) (lf 3473689)) (node (node (lf 122606352326807) (lf 9372080982320913285148) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 7305649320498383061004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099004218327990436) (lf 129755526299716) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293521)) (node (node (lf 8412526040113757855906) (lf 9298023799943902789678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 6936714440123032567822) (lf 56630687899719) (lf 56630687899719)) (node (lf 137455329886418) (lf 8781641074365243818044) (lf 137455329886418) (lf 137455329886418)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1144046258828066868) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 7231970431693979353102) (lf 14027399305) (lf 14027399305)) (node (lf 1693423836756607032) (lf 8781650085962545086532) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1215988393071165446) (lf 109964048269376) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1071961176664227982) (lf 84671522357256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101239449) (lf 114359544709146) (lf 15101239449) (lf 15101239449)) (lf 141304358969585)) (node (node (lf 51131384569883) (lf 6862972507520915324956) (lf 51131384569883) (lf 51131384569883)) (node (lf 1414197357230645274) (lf 8707854069482969071624) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 53332555735073) (lf 8781442902787499622436) (lf 53332555735073) (lf 53332555735073)) (lf 3424553)) (node (node (lf 10625756950164884652056) (lf 1080962877890134056) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 8191147079233580695564) (lf 1581121) (lf 1581121)) (node (lf 1639370194860933164) (lf 1818718) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 125354929586206) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 1144046259230720058) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184724396580936) (lf 8781650056275731136526) (lf 184724396580936) (lf 184724396580936)) (node (lf 70926889492573) (lf 9445732873716808532038) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182836931263069306884) (lf 16107880534) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132503030833321) (lf 87970057289736) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869851) (lf 96767761055776) (lf 6241869851) (lf 6241869851)) (lf 3326211)) (node (node (lf 121506572230797) (lf 9371783744745506291740) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 6936615359831718608908) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101206689) (lf 8191345250811324891172) (lf 15101206689) (lf 15101206689)) (lf 3326269)) (node (node (lf 1008911880453079192) (lf 7084360466799689891884) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 8707754992490189996044) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291503) (lf 8781532981377116962864) (lf 69826438291503) (lf 69826438291503)) (lf 3195245))) (node (node (node (lf 11208351879) (lf 102266124582956) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 9298276022413756923988) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 96767358402586) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664395965) (lf 130856648556636) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214797321) (lf 17047617662) (lf 2214797321) (lf 2214797321)) (node (lf 134152768102564) (lf 114358336749576) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103322218709) (lf 8781496943784004911136) (lf 139103322218709) (lf 139103322218709)) (lf 3244303)) (node (node (lf 52229017165839) (lf 9150593952646429409308) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 6493974566855176880140) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162274341) (lf 1441840) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 95119098552483) (lf 9298167914032467279916) (lf 95119098552483) (lf 95119098552483)) (node (lf 680003) (lf 9445795892225754628108) (lf 680003) (lf 680003)) (node (lf 1085498367919390896) (lf 140749300564016) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 139649654702126) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 76974940848136) (lf 1433647) (lf 1433647)) (node (lf 1540282755446259734) (lf 8781442897289941483546) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 1153061708313116862)) (node (node (lf 102815008792731) (lf 6420223628153316507676) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 8191237149027105013768) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451359) (lf 140748226822176) (lf 69825364451359) (lf 69825364451359)) (lf 3326235)) (node (node (lf 105014032031887) (lf 7895981169550786134046) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 8781388846397831544844) (lf 4228341807) (lf 4228341807)) (node (lf 1612349146651181094) (lf 122059079008326) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3359063)) (node (node (lf 8412526040113757855876) (lf 7084387492795500675124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575462789254) (lf 8707601871202370748430) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121131093) (lf 140750105870396) (lf 8121131093) (lf 8121131093)) (lf 3277185)))) (node (node (node (node (lf 89070240841860) (lf 126454307012636) (lf 89070240841860) (lf 89070240841860)) (node (lf 26940786647049) (lf 8486367067296275890234) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712327) (lf 107761669537806) (lf 1712327) (lf 1712327)) (node (lf 17249018041) (lf 140750642741316) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745353871) (lf 123158724870216) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622121) (lf 7674539163777948139528) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950537) (lf 9445723842328297963546) (lf 16711950537) (lf 16711950537)) (lf 141304224751809)) (node (node (lf 33537319477261) (lf 9371729701549977747484) (lf 33537319477261) (lf 33537319477261)) (node (lf 137451705696443) (lf 8781650052977196253192) (lf 137451705696443) (lf 137451705696443)) (node (lf 15101321437) (lf 8781496945983028166692) (lf 15101321437) (lf 15101321437)) (lf 3309873)) (node (node (lf 10625756967207516209176) (lf 9150449844055423057960) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567473) (lf 7305757406889440149516) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091621) (lf 1933420) (lf 139104396091621) (lf 139104396091621)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 139648580960286) (lf 13221601413) (lf 13221601413)) (node (lf 828759099802173576) (lf 9371954901322555981888) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184724396580936) (lf 140747018862606) (lf 184724396580936) (lf 184724396580936)) (node (lf 68727329235005) (lf 9445804931310846591046) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981059645553180676) (lf 125359358771296) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 8855301943827497320616) (lf 6493992579054663139336) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1810525) (lf 114359947362336) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 121508719763613) (lf 9298059818845317169180) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 8781289767206029213708) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 9445723847825856102436) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 9445669791436188024844) (lf 106115288670369) (lf 106115288670369)) (node (lf 1648386740300070958) (lf 8781541988576371720240) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3162479))) (node (node (node (lf 9740061028098481635332) (lf 117659287601196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 1144046261780856928) (lf 103915728511117) (lf 103915728511117)) (node (lf 7852433477) (lf 114359544709146) (lf 7852433477) (lf 7852433477)) (node (lf 9445872513899808129212) (lf 130856782774366) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805780631) (lf 9297996766251510611992) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 129751499767816) (lf 1564857) (lf 1564857)) (node (lf 123160135106716) (lf 8707745996286051516448) (lf 123160135106716) (lf 123160135106716)) (lf 3178773)) (node (node (lf 52228882882575) (lf 9150611967044938924060) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 87970325725196) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 1540156) (lf 130307497681061) (lf 130307497681061)) (lf 3195211)) (node (node (lf 125905692598437) (lf 9371972904725949218860) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 8117261024846317568014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811091) (lf 107764756545596) (lf 811091) (lf 811091)) (lf 3539321))) (node (node (node (lf 221195) (lf 125356405981236) (lf 221195) (lf 221195)) (node (lf 61026049777679) (lf 5682236760618164142088) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631495) (lf 8781496940485470027802) (lf 122609976631495) (lf 122609976631495)) (lf 70927023841377)) (node (node (lf 102265051635858) (lf 1080956280014962716) (lf 102265051635858) (lf 102265051635858)) (node (lf 12416622745) (lf 7674737322161552801800) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357932668993566) (lf 108862657576996) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3178785)) (node (node (lf 8191210140627843104910) (lf 8265006123018195828766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 107761535320076) (lf 8523341871) (lf 8523341871)) (node (lf 130857387475110) (lf 140750776959046) (lf 130857387475110) (lf 130857387475110)) (lf 3490135)) (node (node (lf 6912548903) (lf 8486340042399976734772) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453641) (lf 108861181181966) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389566517) (lf 9445624786226239815748) (lf 8389566517) (lf 8389566517)) (lf 85772107743256))))) (node (node (node (node (node (lf 286727) (lf 86871887822876) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 1080969475765305396) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 129751902421006) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712114357) (lf 9445669822222513602628) (lf 16712114357) (lf 16712114357))) (node (node (lf 9887652997285959254020) (lf 116560715481146) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458762415) (lf 7305550239107557474312) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255881) (lf 107762474844186) (lf 15101255881) (lf 15101255881)) (lf 70926889590881)) (node (node (lf 33537319477275) (lf 7379472334386467536924) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 8117504215927661133832) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 129753378816036) (lf 53332690051153) (lf 53332690051153)) (lf 3457315)) (node (node (lf 35736342749209) (lf 9298113863140357341214) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 1146892) (lf 17114341567) (lf 17114341567)) (node (lf 8255299691) (lf 130855843250256) (lf 8255299691) (lf 8255299691)) (lf 3277149))) (node (node (node (lf 4630585349) (lf 92369580261406) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 1080980471284400186) (lf 97318121824421) (lf 97318121824421)) (node (lf 1958087) (lf 8117504219226196017166) (lf 1958087) (lf 1958087)) (node (lf 8523833403) (lf 8191345269503022563398) (lf 8523833403) (lf 8523833403))) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381414440) (lf 9445426594857286320136) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1008923978503880856) (lf 130852219371546) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9482770506747171700928)) (node (node (lf 6241624093) (lf 7379535384781250838556) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026805) (lf 9445795890026731372552) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305041) (lf 107763145932836) (lf 15101305041) (lf 15101305041)) (lf 3473719)) (node (node (lf 106113677893785) (lf 9371954888128416448552) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 8117450174931155845132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399366828) (lf 7231970450385677025328) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408231))) (node (node (node (lf 1543626759) (lf 117659019165736) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 9372081002112122585152) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 6936714446720102334490) (lf 6107619411) (lf 6107619411)) (node (lf 141304224768237) (lf 129756331606096) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10671546515) (lf 139653010145376) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 8191093033839028895752) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 7231916398394055458848) (lf 68725987057693) (lf 68725987057693)) (lf 3195149)) (node (node (lf 990895282651873420) (lf 9298113862040845713436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33538661785629) (lf 7674539165976971395084) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 140748495257636) (lf 15504023779) (lf 15504023779)) (lf 3260741)) (node (node (lf 29140078370853) (lf 9298023798844391161900) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 9445723834631716569100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507191877809) (lf 8191345257408394657840) (lf 132507191877809) (lf 132507191877809)) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 138550008840236) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 5239505895649074839560) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 130852219371546) (lf 16443482325) (lf 16443482325)) (node (lf 14093889002893577273406) (lf 140753461313646) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12416393353) (lf 8264852999531353325596) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 8117360100739585015816) (lf 1368215) (lf 1368215)) (node (lf 69825498701915) (lf 114359947362336) (lf 69825498701915) (lf 69825498701915)) (lf 3326229)) (node (node (lf 105014166282395) (lf 1144046257217454108) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697964) (lf 6493992581253686394892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705543946405) (lf 120959433146436) (lf 134705543946405) (lf 134705543946405)) (lf 3211601)) (node (node (lf 125906229502117) (lf 7084387489496965791790) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 8117288046444081840142) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056419) (lf 114361826410556) (lf 2056419) (lf 2056419)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966515908636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 1080989266974900276) (lf 11745419399) (lf 11745419399)) (node (lf 14027399365) (lf 96766553096206) (lf 14027399365) (lf 14027399365)) (node (lf 16443547829) (lf 8781641078763290329156) (lf 16443547829) (lf 16443547829))) (node (node (lf 11544002701) (lf 136351925076026) (lf 11544002701) (lf 11544002701)) (node (lf 1071953480082833550) (lf 8707502788712033533960) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711868569) (lf 7674737332057157451802) (lf 16711868569) (lf 16711868569)) (lf 14167680482238421270592)) (node (node (lf 6241361947) (lf 1080958479038251036) (lf 6241361947) (lf 6241361947)) (node (lf 1414164371881811994) (lf 8781587002582412951560) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 53332689952801) (lf 7305703376888051138596) (lf 53332689952801) (lf 53332689952801)) (lf 3309861)) (node (node (lf 53330676293661) (lf 8412490009113151242280) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226783) (lf 7231916387398939181068) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478765) (lf 129757136912476) (lf 68726792478765) (lf 68726792478765)) (lf 3211615))) (node (node (node (lf 303109) (lf 105563719991326) (lf 303109) (lf 303109)) (node (lf 97318121808009) (lf 9298194943326812946490) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958031) (lf 8781641049076476379150) (lf 1958031) (lf 1958031)) (node (lf 139654890217658) (lf 122059079008326) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 3557007385) (lf 136353669906516) (lf 3557007385) (lf 3557007385)) (node (lf 106114751783081) (lf 7231844327605877866504) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 7231862355198526914592) (lf 6376104027) (lf 6376104027)) (lf 3162371)) (node (node (lf 103914654638235) (lf 1080966175619760156) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 6051171644292049518604) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890896033) (lf 108862657576996) (lf 123709890896033) (lf 123709890896033)) (lf 3440955)) (node (node (lf 1008894837821505688) (lf 9372062974519473537064) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744829) (lf 8117459182130410602508) (lf 141300197744829) (lf 141300197744829)) (node (lf 1957999) (lf 8117450194722365145136) (lf 1957999) (lf 1957999)) (lf 3539303))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 1117024663211278420) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 8191093043734633545754) (lf 14430134419) (lf 14430134419)) (node (lf 141304224653501) (lf 8781650099156684619868) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429642887) (lf 16108011622) (lf 14429642887) (lf 14429642887)) (node (lf 103366442524836) (lf 103363220307976) (lf 103366442524836) (lf 103366442524836)) (node (lf 12839492374438441861148) (lf 96767761055776) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326221)) (node (node (lf 52229017165851) (lf 9371909845535072895004) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 8707556834106585333772) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 114361021104176) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 88255274378863047984037892) (lf 8265105209906579554348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602263833815416992) (lf 129751768203276) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141303419117745) (lf 8781650074967428808752) (lf 141303419117745) (lf 141303419117745)) (lf 3252619))) (node (node (node (lf 900803497552822404) (lf 123156980039726) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062946280693858444) (lf 7305541231908302716936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470535) (lf 8117360110635189665818) (lf 52232641470535) (lf 52232641470535)) (lf 1153061709118554334)) (node (node (lf 85232590831888008332066826) (lf 9297870667660967264284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 8117414143935113560072) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 122056528871456) (lf 69825498701855) (lf 69825498701855)) (lf 3162395)) (node (node (lf 105014166282383) (lf 7822176178857304195102) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 7674584201973245181964) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 130855037943876) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342673)) (node (node (lf 8412490009117514285188) (lf 1080987067548958766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664485213765386246) (lf 7231862345302922264590) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2007157) (lf 122058407919676) (lf 2007157) (lf 2007157)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 9372080995515052818484) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 103363622961166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 206716307144760) (lf 9445732872617296904260) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 1215997189164187654) (lf 123158187999296) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1450033) (lf 6493947543058389352456) (lf 1450033) (lf 1450033)) (node (lf 16711852233) (lf 8781587012478017601562) (lf 16711852233) (lf 16711852233)) (lf 141304358904001)) (node (node (lf 2214830093) (lf 1080959578549895196) (lf 2214830093) (lf 2214830093)) (node (lf 105016045559963) (lf 8781641045777941495816) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010313249) (lf 7231970443788607258660) (lf 70925010313249) (lf 70925010313249)) (lf 3457321)) (node (node (lf 87046201075363972919820312) (lf 7822257249148155150376) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738356162593) (lf 96766418878476) (lf 35738356162593) (lf 35738356162593)) (node (lf 1639378441399517228) (lf 129757271130206) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 16107421726) (lf 11074084997) (lf 11074084997)) (node (lf 828759099802173604) (lf 1080981571198697536) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 184724396580936) (lf 9445732842930482954254) (lf 184724396580936) (lf 184724396580936)) (node (lf 70926889492541) (lf 129755660517446) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10182981046451145162756) (lf 136353804124246) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 132504104607917) (lf 8781370829800298774536) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255168603) (lf 103364830920736) (lf 8255168603) (lf 8255168603)) (lf 3547567)) (node (node (lf 121508719730843) (lf 7822320292945868685340) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 8117206980551277395980) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821409) (lf 120957285662756) (lf 17248821409) (lf 17248821409)) (lf 3350935)) (node (node (lf 1008911880453062808) (lf 8264952087519248678956) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 9445624755439914237964) (lf 106115557105825) (lf 106115557105825)) (node (lf 1648386740300103782) (lf 8117459201921619902512) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 105564659515436) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 9372081013107238862932) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933445) (lf 103364428267546) (lf 5704933445) (lf 5704933445)) (node (lf 139104127525053) (lf 140752253354076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410057) (lf 138555109113976) (lf 3825410057) (lf 3825410057)) (node (lf 134153036538020) (lf 120955406614536) (lf 134153036538020) (lf 134153036538020)) (node (lf 139103322218653) (lf 7305793446681575456800) (lf 139103322218653) (lf 139103322218653)) (lf 3260687)) (node (node (lf 17044242358287) (lf 9298167905236374257692) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557138589) (lf 7231844329804901122060) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604257418382426148) (lf 129754184122416) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375433)) (node (node (lf 99517145063587) (lf 9371954890327439704108) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 9445804899425009385484) (lf 1613893) (lf 1613893)) (node (lf 9445818464107209818288) (lf 7305793462074738245692) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3449251))) (node (node (node (lf 900812294652502148) (lf 102266661453876) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941189316623) (lf 8707493781512778776584) (lf 26941189316623) (lf 26941189316623)) (node (lf 14967038163) (lf 7231970438291049119770) (lf 14967038163) (lf 14967038163)) (lf 1148555359906676926)) (node (node (lf 837756402579759250) (lf 6862945485923151052828) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639513) (lf 107761266884616) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 96768029491236) (lf 69825364418591) (lf 69825364418591)) (lf 3391773)) (node (node (lf 7010483411371519295630) (lf 8264916051025648255006) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 9445471633052583362572) (lf 4228341791) (lf 4228341791)) (node (lf 1612345298024710182) (lf 1622086) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3408215)) (node (node (lf 1368103) (lf 7379535397975390371892) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 96766553096206) (lf 1646665) (lf 1646665)) (node (lf 8121131061) (lf 8117459212916736180292) (lf 8121131061) (lf 8121131061)) (lf 3309953)))) (node (node (node (node (lf 1089541) (lf 16107405340) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1080969476167958586) (lf 31338833158153) (lf 31338833158153)) (node (lf 1827025) (lf 8707745986390446866446) (lf 1827025) (lf 1827025)) (node (lf 140754200461496) (lf 9445804930211334963268) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 95668115988614) (lf 125357748158536) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737416605737) (lf 8117261021547782684680) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101141145) (lf 122056126218266) (lf 15101141145) (lf 15101141145)) (lf 141304224686273)) (node (node (lf 51129505521677) (lf 6862999529118679597084) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004373065261210) (lf 9445732839631948070920) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123710025212065) (lf 7305793448880598712356) (lf 123710025212065) (lf 123710025212065)) (lf 3391797)) (node (node (lf 106113677910173) (lf 9371810772940340330536) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567457) (lf 103363488743436) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507057823917) (lf 1949806) (lf 132507057823917) (lf 132507057823917)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 94569274638376) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802157192) (lf 9298194946625347829824) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 132506252353737) (lf 8117288053041151606810) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792364093) (lf 120960238452816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080579607) (lf 126458870415456) (lf 2080579607) (lf 2080579607)) (node (lf 1080961229026328744) (lf 6936714436824497684488) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725987057755) (lf 120957017227296) (lf 68725987057755) (lf 68725987057755)) (lf 3227913)) (node (node (lf 121508719730829) (lf 8265096193911231774748) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 5903651734897633214476) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181475939) (lf 122056797306916) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 1351717) (lf 9297996777246626889772) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 8191345237617185357836) (lf 141300197695665) (lf 141300197695665)) (node (lf 1144046262788341934) (lf 8117504237917893689392) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3211631))) (node (node (node (lf 9740205143286557491204) (lf 123156845821996) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 1144046262049292388) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308438262509879364) (lf 120956614574106) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9335178535360133824700) (lf 140752387571806) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268893321) (lf 1080987066072563736) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 130851011411976) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 8781532972581023940640) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3195157)) (node (node (lf 52231030431759) (lf 9298185919634883772444) (lf 52231030431759) (lf 52231030431759)) (node (lf 103915996946589) (lf 8707583855704349605900) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 129754989428796) (lf 125909316706469) (lf 125909316706469)) (lf 3260747)) (node (node (lf 99517145063557) (lf 1117024660526923820) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565910645915652) (lf 84671925010446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1666398940121808978) (lf 8781532987974186729532) (lf 1666398940121808978) (lf 1666398940121808978)) (lf 3187075))) (node (node (node (lf 1155085) (lf 16107601972) (lf 1155085) (lf 1155085)) (node (lf 61027123585039) (lf 5903597689503081414664) (lf 61027123585039) (lf 61027123585039)) (node (lf 999917328870719638) (lf 7305793443383040573466) (lf 999917328870719638) (lf 999917328870719638)) (lf 70927023841345)) (node (node (lf 102265185853586) (lf 9297915703657241051164) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622837) (lf 8117459179931387346952) (lf 16711622837) (lf 16711622837)) (node (lf 17114603743) (lf 114360215797796) (lf 17114603743) (lf 17114603743)) (lf 3211553)) (node (node (lf 8191210140627843072142) (lf 1080969474288910366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 108861046964236) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 120960238452816) (lf 7449976939) (lf 7449976939)) (lf 3539287)) (node (node (lf 6912532515) (lf 1080966177230372916) (lf 6912532515) (lf 6912532515)) (node (lf 44535120437257) (lf 114358739402766) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564565) (lf 8117504248913009967172) (lf 7852564565) (lf 7852564565)) (lf 95667712540696))))))
set_option maxRecDepth 524288 in
private def p27409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c263b0841a8e0f1d6c20d42db8e4e0b6a0dcc70703711ac638481b8801f1ac400746b58d6a003a357c6af001d3ed6096808a9cfb01ec73e4fb380720f9276bc6971dad3ec622984dc8f231f043c84ef380f2042c0518ef3010d3ebe206806e9f5b1d0c35e4fab8a563d2a7d4c40d0a56038c03a81af0cbf08cc115865e84270a0410947c38f261f0a7d3c46507d13e9633185ba8387070c05a4fa381c606da7d0c03908ca3e7e20983e29f3b0ef47c94097809601ec1e986bd0da61d3c02f8061012a025c1f780c106f607ec7404f9b805a094c2aa86b29f3301ec35e86d300be02540698f97829606ba7c9c04f1f253e561d8828705853e2603c8f889f2701441744f918afe16ea740cf3b00be0bcc7404f8f8c62153c2cd499f933e088a7c6cea30b293e2e09d8f549f0f0fe40168f8708713e260108f888d871cdc3614f899f0a3e1e3b386c701013e161fe84389f0737bc2868de680ef143421d407580ea004403b4f818c1219627bfc465007e0f8a7bec63f099d07d60228f3a83db07d400a81ec82e705cc1744f7b8f121662394c2db0e7e1ca2378c7e10de11e0e3ea86128dff067437f878296f709345bd4f798d7a1b1e3f086c69e9b09347a64f77807e0f925dfc3a31be91e1e3c387c10e8d2d2e7bb8bbf022a2d2a7bbc111025232627bac63f0b2d3dce1c5831e9ee3145c2674f6f8e06064a7b6c39b05453dae07181b48f531f5c3d447cb8f96177a7b4c01903dd1ed67a487668ef31ed43f087668dbf1af4032c7e10dbd018e032800100c51b863e786e08dfb1f5c3bc46ef8dde1f7c37e4f678c7e38a27b2c04d006a01c27b1c52909c11c1639b87049ec318e47154f5f873606627aec03908260f927adc0a301693d661c58f578c560c727aac03501153d4e069805c8e671f843994f518a12133a7a7cf3303693d3613888628d9f1cdc3674f4b88ca1372381c7c10e053d263f087828e4b1c9416d47f18f521f5c3f84f478242133a7a2c13b01153d0e01080829e8310f41538f3f8e3a1db279ec13d036d3cee01080608de71f043794f399e62020a79bc25705753cd631f82550252165c73880848f131ee43c44f33876a0f041744f319ce2165a797ce170a26382238ec7930e393cb63b784369de300b47784f2b80260242794c0790052045c0404f2782d605bc1744f2583fa076a791c51508793c8673885948f731e4c3dc4f1f807e0f9a39dc38d0e753c7601c841307cd3c6e17e82d29e33017c368c6d10fbe1aea78bc2e105ba060278ac51f09c11d8e3b1841a9e271d0c3b34f11805a3c3e0418f0d886e3c2e36787370edd3c2629584e09e0f0e2c18d46bf8f9e1afa764c45309b51fb676487ec9e0b1b4c781c7e10f691a5625584a70d2a3c063028ed49dff0e1c34b83cc9dfb03b41894efb85c20b740bb47398e721fbe3f787ec9df312e40ad80ee9def3bbc0414ef58da61d0e3f087429de703bc73a86c49de302041ed8eef8d9e1cdc3a54eed8ea21f3c36a4eeb8f1a1f7c3b2473d8e7a1cfc3f5472b8fde1caa3bac0c30ee93ba66e18dbb07f236ca773c2e501d13b96061844508e53b8e071806e9dc3038c0d84edf88c217b276ec38507993b6e2f4865a9db30c2475c4ed786020e1c15c83c69dab0c2430f47758bea39bc30b8ec90ee93a0611182db1d021c42769c0c31cdd1c860938b488af3151c2bc46b78d6e1c82768c3870ce93b3e314866e8ee71f9c3b94ecd86b20be4765c60b05a53b263f787d09d8f0bd476346b98e561ae43e886168fab1f5c3ea417d867605f2763c22516a7185c38bc7170f8e1f6238fc2f905a517de3e98616838f32b4661825316a505f617a85f7038e185c165871f0fa505e60bc82e502f92cfe0878b3e9d8b065436386ff8fc21bfa761c52709b91bae37580d89d8339bc0fe81db1d7f1dec3d5c7c70f553af630382ff0c3d3aee35c8eba8f931ae43e485de9d771dd4737471f8fce1c7a39dc62d0ce51c8e35c872305b51c5639d87d70e291e963f787a48dd71bac3eb873a9d73180430f4eb78c1e0b5275ac3910cea0a0c1744eb381c601ca560cac307f22b02758ccf71aae094c5bc4eaf84aa3522756c3751d57188c188499f8f4a1fbc38846e38fde1dd2148c6290ce10a3e14782e30521084e0dd82128cc31f04371465f82ce058c174465d8cc2178432e45e38c560c822b7c6090cbe15ae2f385688a970b6c7408738841b08342a5857a879f15ac2f1856e87970f3c16e83ca933b267c4cd868113393aa609d83bf807a022a1d9c3bf07660ba2753c2671d4b00ec0464ea38f6e1d163e78744847b0c0411e8ea185c60f1a74fc03d07c93a7601e808c9d370c0418381b49d330964046423f841215f211cc23905be08fa74bc02b048a020c74ac2a10d8e1f8438d46b381061b24359874507b93a4e3658e918f821e1a747c3d10aaa0f72746c3d10aaa00cc1ee470f8f261c3a745c27b1d09073e01581cf010701e40414e89806608741fd8e87808a0182742c07b012d3a0e18382368eef11c42ef87770fce1f2a3a6c7df0e993a063f787229cff08bc0384e7d8096025a73dc6c51cf31f7c3684e7781b60ba273ac7df0ddd39ce37887e10da539c63dc87930d99073e0e786c90e1b1f3c38647998f361e62737c44508e139b610482e89cd708242bd4e698a7a155a0edc53d0ae907560ea81db0039) (q (ReplayFast.packedGroup 6 0x3dce07a8f72a1eb10e48658e84a15718a43394f51895e3d42747c07b02b612e485580948e9f1b2436387451d1e1d3c1ee50f38c92136a878c02b04a6020a877c507086942f685e8f84a1db0e4c33b50eb8a2610d2874c5292181439e31885aaa1cb1ecc2cb4e9980763a624cfc7a90dfa15d42ee84708e9f011435e874f00be01841f882f3133d438e3c98f2488b3011425784588e27088c3898556a1c304c426e47138ee21c4a82cc02320b1437e86f8f0b1e45437e01090dd823e020286dc6310a0a136a86cd0c5086d435e09d905081bb039406e82e8a1ab3f9c35d50d3878605a40d950d187860b12867c7b90b2943367f38764a1971b6c3b750c98e0e1d92863c7651cf23a02862c6c30edd430e02290238042408a860c64d09b542fe2b2825b0b5142f63a88768a1773c2c04047b58f6a134a85cc0210b2a42de7388082a16b3c2c04150b3896a1c9a7cac0a31f2942c60148082a15f39e438c50ad82aa0262855c6db0ec53bd601383fb1d023bd41ee50a38c1e428a744c3fb004e3a22854c2470afe1c2484150a7842a0afa7fbcff707b93a2674485551fa51c263dc87088fbb1ca43ee4777806615541ef44b38096025222cc4b30962009c1fd83ef00be03041ed83dd07de0fc422c853d0eed4296173817ea147079c16850a184f602627acc0fd1eb203e284fc6311d91427609a808aa137116c80887871ced145e31a851709a5426605b800500bd41c622983da8c5b028c838438d8c5a0e343385097808600c482c8fad202300c4808509584c20232849c1550a1641aa848c55b0ac217b2847ce91083542363698f0320fd422e36d878aa11316e43e186d8a0cb008c02190590d7639e48325087829a3a02842c465080a0f8a841c55520fd420628e84daa0ff15fc2ca507d81a601ca06fc0e701be0ba27e6c4b520e2142c73a8fcca0f70a1404f5079a07e021a83bc04d1f3541d601b804d1cfd39de2858e76a0e71af43638ef2a0e3053c837c4b901dd41b629484da8387070c3575023822e408c82c417382ea05ca4cfc1fd133e3c92737c7290efe11c473784b109991bbe3778194a0d7418c0ca90698e061b5a833c03700dd41960a68094a0c7055404a447788ee1142830c04b029a041482fc0951cf6020282ec04300bd416e81f8080a0b3035402f50578a12132a82ac26720a700ec048505184c2023a827ceef1f71413633086caa0970914041504982b61e8a823d03d1cf941160ad809883af075c00e50438a621382820c0e31f3540fe77783dca07b1b4c3638082a077183c16b503982d203e281bc0a302161cfa81ac5a90b5a19342ec50339f8e40c6368805ca05f126c0db502d803607ba7bbc5651eed407e122821d203e07d2815c007039d40a607281b6a04b158c2ae9024a04f14f40fe85750bfe1e9c3b88556a04b138426e86491dbd0e261c48f56a0473de40405021848a3a2480fcf791e854076092845b0f61406e3a186bf1feb3fd47a1501982b602527d3c03f0aca3e9a7f5c0391fd5405e209806ea02b19342d250138072038c7f5501188b60f6a3fbc25b0fed403e1308e9ca01b00fc2b283e8a0171ab435586290ced40261c6862d0ced177e2ab879f0bbd401e3d582da8b8317042d450058de6106a801c54f0b5140067d683da9fff00dc026822f1ffb038c0364f9589721d8c37a80ee8fef00dc2e0822f057e3e54162828301c21fda73bc4af099903860708e769ff71d2c7fcc6cf01013fde3a687409feb00b41fd81f503920f727f9c74f0d8e02027f8c0d308a602da7f7c03b04b202227f6c44d01513fae203805300dd3fa6051810f01dd3f9e73c80949fcb059c07e8fe39eae3c227f0c03d1f4d3f7e31a859a9fbb15443f0458f88b600c42c7858d09a21e1c7dc4fdb802e01ba7ecc4b50e0d15a61f1860d0ad13f5e01781d30176153c22983e89fab18d42cb4fd39f5a0f727e8c3fb07b53f3e07180749f9b1e042664fcb9f2601b27e4c28f10193f1e0218e8a9f8b0f0c0da47938f261e9a7e1c4af0ec53f060dd801c9f7f04940424fbd8b2e106426745678abe159c2f64fbb82ba1ca27dcc45b07bd3ede06d87c69f3b12d405180f08ea716e43e187529f3700dc117806c9df30ec47ce4ef380420202778c4b90f453a0602180948fef3e7403647f5849a3d0a3f3c0431d091cf639e86428fcb020c0008e848fc306e416d47df8c5a0e3418e47d784f639f23e7c15b0e7e1f3600280948f9715fc13d85ba8f8f08ac11982e88f8339e474247bd80423a023d8c0791de11ace01686b28f4700a477947a184962dea3cdc3d11f351cfe03e8ef887b70f441ed43df87a20f7a1eec3d107b903c603e80f087e30f4c1f840ef80fa03ba04cc07b0131026e03d809a812b01ec04a43ef87a60fba040c0790101021603c8084810f01e404346b18e7e1ac2398c73f0e611c963eb87248e6f1f5c3d046b58e6e1ad239ac7370e691bd639b86f48dcf1cdc37346db8e6e1b6a393c7e10e4d003e3f0800e8e171f84385477d8f361df20dcc7c703711e7e3e387a28eb31f1c3ac47938fce1f2a3c6c7e70fc91dc63f3879e8e5b1f9c39646f78fce1bda3b0c7930fed1d7e3e087f48ea31f3c3a844498fbe1122383c7df0e0d1abe3ef86ae8ebb1f7c3de475b8fbe1e322efc7cd0bbd16263d8858888931dc4224441b8ebe106a393c75d0835) (ReplayFast.packedGroup 6 0x493274bc27b1d2d49967778fbea4374814785921a9dc70134771526384f6452a930c26d1d39497e3ea872ea1330fe47465071a0e213727ccc0431f313cb602190628c5b040c316426784ce16b2373c51507fe009c22d80d502363cb436186e72131429e13a90a6a4bb153c1f0525b82623eaa8cac4cd1d22465292cc039080e0f8a863d0c71e45495e3b48438a4ab08748fa52538a1e10da928c3fb2245493e01e846507c5493629a8440a49712bc383506b82aa41aa924c0a30e7d46460d191909f830d4c1c4405780ae3f02923c6750e760e1c1b546438c46190a920c5f9248149162768ed2a487184478d461585ea1852920c5910c460cdc32042f785ee45da91fc2f50c311e0e3c187e8a1ef1f5430a46eb8dc61f8a178c0bf05e21bac87b523d8c160b4291dc25319fd48e611781ee87230e4433a52378cfe48d631086669fcf3f9c77952338f1a1f4a918d0cb208948be32884e0a45b0b9c14a522b8c4e199a839c021008641cc030522985f6183c0f082d4a44f153c82d43a985de0ea411142ff85fe0b4a912c2ff0c0e0b42911c2750585456e32b85aa8e7f056c39f8e7322b548861ad83caa43f026485782a2a43b0e7431c868ea437047c0425219806e0b3411881eaa42f0a8417782a2a42b090c7b65213827e4802908c1350121412e015904a8cab19542f6520f8a26476a906c14b22b9482e12191c8a4133f1c13d9206832704340a6839b01aa064a903d0af0541480601d92008327064c8348e80a40b145421d52038076098c046520184c602428f9c04507fa47cc7c251ff85fa0b3a8fcd1f91d094326271849109c110d68648434a3fb011c0a88094a1ab435402f51fb88d612b27b4c0111ed147e636c87c30b751d4e3a991b8a3ef0b2444051f5808610e48f9d0c500c147c61fe8f85218a07d28f7c03501193c9e026823304563c9c04f51ed84f63a5404251eb8da61b1c8854f3d876e3cf28f4c13904ba02220b1c1351ea90296052816301f1479e17d82cea3cb04e404451e3845206ec0f551e19d2602128efc22f058947762b1855d0bd9476e889910aa3b3141c21d51d780720f9a8eac63f0afe3cc28e9d0111e2643aa8e8c1fd239f14f42bb51cd82a63a027b5c5351ed5177e2bf85870bbd472e134808ea3930e6c15351c7896a04240774f9f806a3e7a8e2c1210a1612bc7be51c38ef216528e0c02707fe0f6a8dfc02d07b51e4e29e85830f26076a8dec0432222072479d51bb850a0a0406e8f27036946e602283f0a36f09340414fb182023ec28dac3db23671e1c26551b18e921ee42c94ff98a6611023c5c4cf1ff21e2a8d7c0d3036d46b632785a6a35704d426e51a9883a107c23f51a79c8e0fe471b4cd38246045c66951a582221f3a8d1c03d07d14686021919fa1b2017a8ced0cb0875466e02283fb00bd46665a98222a32f0fdc82d51958ed610da786cf0d0101464e1ff8b20a3230c0c1e4518f880a0f828c6c3ff086d3b9e1818ee70791462e29590fca313006c0f85187865221e23fec7fd101e02cc40a518581461cfa8c1c15b1d0146060918080a2ff204c40a83d9103545f644e88a907b222f28bdc4d7113945e609d808ea2ef17d430a51758a0226d61c98674920b04fc04843478ace0d1a480c87f11320c9c4464347807e0fa21a0c341068e0cd44fa433d867a0cac480832712090cae19e832b066226d28b0c04321aa01824decd9d136709546ae490398c641246ca40f1814600a48b080f0867b240c4d9833d1379271e1248eaf1aad26fe4dc89bf1712093c68349bf9372094412a8b64937345d44e389b9064e26fa8bad175137a0ccc4da5175865a0cfc4d94fd3804e3f4c8b65173984a056c6485171877606ca8b7c3dd1e2610da8b6c3ff004e017a8b5c02d01053c660218f191d0945a609e91678ca2137a3e7ce751cf21f3a8b2c6c722c71d9c21c505b805a416a064c0c90039458637986cb010d457e30882d4a2bb010c04d437d86fa1c8a3cac7ef0f29456e025809aa2b33c4c21c515780620f6a5b4c24d048e092c5b446b78d6e1faa8aac72b0fc5454e6438c1d175641247095151805a3bdc1ed514f804a453602180609447044404246b387a21aca4c0ce791cf924ee511893b01da26028a5d045229339cc39f51479f2601ca068c013002203428a2c57f0e0d3f9e0218fe70d89450e01a806ea28304948858e93099944fe88783f9227b1d9c3a19010a27712bc3934fa387863e8a89cc04b07e144de8888f42a21b1b1c73c910d0101032e06580c500dd44d601690dca26701bc03882051d0544c674884d2a25f00d484a512d8cc613ea895c13f225309740474f319e62021a893c3b7058105b60b8816d0f8d449609880f8a247012c1f751219f3a02ec19984d0a23f18fc2684fe9896a3fa288ec3ff2021446e3c384d0a23314dc1dd81b6a22f1bd43c551158f0e1332889cf0b08753f967f280f8a223008402187e7012a3cec02f837b017e0a640fd87bca21f0fe4791510d80020252885c029024a0202884c04507dd441e78983da8dbb00b404040b781aa040c05180b70dba39e4843510580de01c406287c68e2b07f438a51038be6184a880c205046d082e00e820b05d11c5611283a98e2a0ea287fc3f9086d43f609d84dca1f7189c18950f98bf6132432143a78cfe0dcc1d350f786e20e9a1b1c3631e35))) (q (q (ReplayFast.packedGroup 6 0x342036cd55085201b2333c6670f2a146a036c06d25fe0ffc1fb83f926022c0489e8429260d3a5674a91b6a60f00b471b91b70d9a1ee42178d2f24de38e2982c3f907fe2c02980ccc100da00b46ce91b70d8e1d9c9509301260710946ca5301a5fe409e1fc8d76a0371d9c3b4901b204d4bfe97f8d54a2db02c48b652ff80da367401692fda2ca46da97dc13d09bd4be617c82e8a5ef146421e52f3848a341a8f2c03b23c944f601b8ee28a7f4bcc7da406d9b0601b45c3913d0a7d445e97891171fd14bd62bf85b8a27b0ffc1fb913d006a2b6a89ecee315b5310e3c4859a8a7f01b45c3913d0a7e4b8c21783d125ea139421c876525ee00ec9798c42a5ef10e43b387430eca0f447da8f45202236442bf92ad18bd4bd629f92e325ea00ec2168d02a5eb14fc21783d11f6a3d148c5842d1cba10e43b288cf18c1462e2168d8a8a7f14fc6e84d978a0e40443c392f08a7f365c979842d1cb6462c29f52f38026059409680f8a31710e43b387432382114c8c54d979f6a3d146cb853f9b1e10a42578c651af201f429f4d97885a365a978c4b508b6043c2664f4f8a6e3d3a89ec06d227a2e1a94ac3cf1191479613191e4a27b2b6c7c5842d1b2a36347c8d13d21dd3b0624c84dc8bbf4a547c843f1808a009c030910907e245b40608ec08a7f009c1e8843923e61d9c3b2821d0e861c9c3a6902723820f7429f91090bfe11bc2ef52ef8b0a177a975d24306c6136a972d24305a6182c26f52b587060f1a036c06d1b053d6e08380d505923d6a8e2cea30b3133ae1ce8cea8dff142c8e281210dfd11661e8874d08b21c1a954c57f0e4d44c63be84708dcf1a8c1e5406d80da4ad45c386e71aa9436e8988746a04f011401387670eca1da43a1874d0d7e47041ee91b9204e0182373ccc10dce436c6ce4c439a0634249728c42a1b74b8c68246e795b6436c37351c98496472286dd0db087106f60de854ca1b710bc6ce8adb08521d9c3a191c108a61dbc38287690d7e3c0c90980d522da35ec6ad857f04960e6c08c859721b60672373c6e71b19233e03e88ce9f7b15fc2cb4f95849618fc7c6c1211f791abe05686ae9cd31da492947a58bfe39a40ed87a50f3901b60368d82919f12d48a2406da56a10a45c3806d1b3922d63a487b90b351f7603e8f9487431554658406d80da33021cbc5551f1901b60368d5485ef14546e3406d80da0bdc03588a1085e175217bc06d042a013401a806f08721db438e842f011a175411f82411006233c15082a7032208041d0839707462304248849d090e22b446888b505ee03043ee406d9eca013401a806d0932127c21684390ece3c0c975842f0baa4aa446052ed8a2a3932975c035011a090421784db0baa18c446085970a1e15fc72e52e9827e09b2973c50f1cb508c6118822905d14b962bf92ac93270a7c14d89929edb092c7b652e1829e4b8283ec21520f93c4e7898e8ca5c745647464f8d8afe3e32970c1071ebd3dd61258f74a5bb12d496e52df87f22eca39ac7350f754b7608484cca1530f448545167826e14a48b352db80fa12d490292d9a28a1d9296bc13509c54b563dc8598a00b01f425c90050c594b4e08d845b1ced4ab603e92aca5a315541238594a56b10a4216842f1b0617541fb83d107fe0fe495a8b01176638dc7178e39009a00d47aa850f087601bc46087f902021d943b780d309124514382819509e622d2967c38507894b3671183fb16154b2e1ff8adaa387470c9504199873e066261fc10b022e049461f502d802640b284dccbd1b02426c6bf52c98c5a2a52963c24f19fd4b167498086a22b116c88a9010a58710bc2148e389fc7059409880f901f6005c95f8fe2a583021c77783daa57f0a140b7809e963f141c2898b1ea57b0fe471452bb84be195c2d35265a4ca404295cc02d216b42d421c52b7824a33b295ac3f919c14ace12f915a9cdb08340f7822d1cd94ac69449252a55f31743168d80a55b12e438352ab81aa416400280b4859b08b416652a98a2a143c6c54e518a1e146472852a79eae03f2952c3f908714a8e09e8f08a543143c21d529fa2260202166c2cd03d94a762f085e70ad94a6e1b380f506d94a6615f82c1060208ea94bc657027a3c5294ac75d0ec94a4e33188d4a48f3c4c87751d58a9e18c42d34f0ba26a3c2c902434184aa4752178cecf248d061e0c382f086570d041954fd387fe3f4a824c4b9209103c608580f09f9b04247e6458f8832163a79ac0791e6946060189180a03b17cc30b40b7804602da511c2551445271e19289c69d5f0934757444987a240721eac3d508913ee60188fb8a3230e148c851e3806e478a91bc373246d48ae1bc922aa2d314c48b450fb86f243ea7cec10f1f393e367c683dca52300f41f1515f85fa457a1b1c60b06c54a3e3018ed4a51b4a2421c528b876e0b12205c053081639fa944cf1307b94a1e09884e0a50b0e0c14952838cae49b2940c5b309f53bae25785070b66476477584faa4ff14248965239806e48e293ec167076206ca735c5471cd549ee0718f3ca09f00b4827910aa37f46fc7d886dca4f30f443d85277807a024293ac4071f6549ce2088fb2a2db01148b6527187fa46e2937c247210549b609b84e2a137046c84d4fb7a4da01bc7db8070a4db014402780e10f8e01d2935c269011949a625791409cff00dc73f52678b8e) (ReplayFast.packedGroup 6 0x1de6a3842500ee34fa790c5551e41297e00c8fd88b1b198c33a8a5e887f094c105858b087e3e6c82085c71a0a26f456d822f0b1941067cd83f71b060fe46828adb262a35da7ecc01500dd3e6e1fb83ff24ce360a21fc255087e357279dc053208110fe10583f7263a10fc760c5c515b510fe105843f07f610746bb443f876e094c12085390b16174468291df15b6082c1ff8d82859b3a44268428780a60fd2105c43f084210fc143820b262e06fc29c8297005a0b347608e6718a22c9411784151f9d3b066cf9265005a15fc9928de90a5e4c84994443f84164c42166cc3d18764c9c60b4287a62e095c10585390b1600b46028287059a040409e80870d921d141ee854f087e3cec2c7c22f1ed2410221fc43f20e6171c10a858c859b082c16692651b190b3614383b7262e095c16691df0b8e08bc15d820b005a14bc9a081b30c620e3c14a81bb2472153c45a83dc859b00b410583b7262e095c60282871d82499458984210a5e4d04591863126510a1e602931704ae082c29c8297005a163c93282871fb23e6c09e92b91c7d0a1e12b83b7045e0aec1418287059a4c6a7ecd0b516153e6e0df802d00f20f440218f4320561acc8a886c50d92153c2a986bf00c2085417981ed1d7a02c4357891103f2466279ec4530c624cba21fc0870d8a39e412b83b7205641cc42c80d3042a163415d843f24193cee9328b129d833d0c36286c91cf21afc79d458f84ae0edc0df82970b1617448ef90b516163144724420b841626ca166c0e100323e6a105c02d00f20f4410583dd0e820b34080813d025e3634631858f1fb10b36016820b07ba1d2c36187411cf21d243dc9317037e301429c8da12222360c1db82411e762b6c8ef85c72666367c6c6933d0c624d02105d317037e30148888d830482153c2248d8d027a0b341db852f1d8206cc79e814b268600dc11782bb205a3da41c7820aa687034c01690d515b5444621c84490eca1da46c68e790d7e444456d927b8a5649ea98dc037045e4c6a999c635024a4cca9a0c3b70a5e06cc1b5930b071614bc76081b31e2a060299fcfbd1b3d4cf62bf8592a67714bc2705339824637a299bc1231bcd45760918df49e77010c82e8f3b01a608540d6915d0575435602190d4899712bc26553358aaa341221fc43f0ba14cce2c7859297db094c12a8beca5b34b6421c53318d7a1b4c888532f8a564bea996c505086d4cae20c84caa65300b42bf85971e621edc080874520e14a9e00992a6a64f15fc992c63702463cc2991c02d1e714c660918086a0573d0c7bc905c98a31ef47a1458d876e4c6229cc5390b1a40ac129825518a14c560298e7e98a30fdc1e1802d0a6e038c03a81b71f8a08bc080814b1a36020479e812f0d8a34dc62892199cea3fa2815c58d0a72301407183c307ee441c90c802d00ea085429b81b71f8a040404386c51cf24c540a5931f1b060fe48158d2ea63f15542c383f91a5d4c560a58215084a4c542aa902ba056025298acd3f2092197c628521987ee17161178fce8b1b163429c8415220d163698b93150b8a14e4602931f048209542c68de701c608bc1e182bb1f36006490c85371f8a0e3c7c9458d845e0f0c12082bb04ea00b403c83d108721d9c3b286c70e8639e404083dd07b60264080858d02961c9c0d984c10a62363298fc02d216a39249918de7263e499471f5323805a15fc85a83411c7e14c40918f31264318c4986531f8a6249ea98dd21926354c5698a9316a63b094c68253178f36341298ac5390786477c1209311a572360a987d2651855488e2bf90b88a734c4429c85cf1b051ef602186c50d9239e435f80951d0a1ef402f4539980a4c4429c50b7805a42da760d317036d14e69118ec104820f0c6c18539058a0b0410a827515b6010c8398f3b02021aec0d98e79261d3b06760922387ee441c6c14ec1a4ca0f0c0168ec107ee441c5858f430a6e1b143648e790d7e010c98a80d32446017298ac1b502960252760c3c3263a14e488393151626107c58d90491d822a8a98ac02d1e86010c98a531d878600b45858e3f1e86010c29893158d8a1b2473c86bf00be0184069821526294c5e06281b2a20f173c8834ec182623b040db5311980a4c5c988825315920ffc98f5311a62e00b460280830d9a1ee498892b907fe2c8c8418ac8a6234b2c2e2802d01061b1c1e1879b26222b2298bcc05037e4c5c98e92cb04aa00b403c83d1263e2c8c578857f08721d9c36387430e4e02041ed84c108a645a4589531f88721d943b48e790d7e444298ec02d259642d298bc3c30b8a4c7456d83ff262d4c76965802d01061b1c2e283c326222b6a883c53908813d5e88384388fbf3d5c3ef86a8a63703847e5531984ae0b121a0c12906814c5e120802d262e09d415e821523e94c5e02190f48bbf177c21c5315836a0b0c8aec14b04ea45723dec0bf06f609f43de474f805a1d3a989c6c70e8646fa988c0430d7a1b4c79d92238fce0854911520d84ea48340da530f8296026a76fc4671dbd3dc631a8f70a61b00b426d84e108a60404960530b826e1382984c215058e07b2983c13101f54c0622d84af223d4bfe1c083511ead06e60ff81b8992b049431a8f3083eb0fec0fa46af8d5e017a3cace451de232520cdc5110746066a2c3c5551a6112de0b98c9480db01b46c1447b8b0e12dc38340d188f6)) (q (ReplayFast.packedGroup 6 0x704578504184be26ca80dc3dd0a9e16b21b6c13d076e097c32b836d257648a49454fff80c6112472986c71e524604678927b1be13fd606f80749bd74b1c6f34cb78b0e32dc1278cac83f300b404186c90e8a0f748a883d10bfe020c36486bf0d8a01e40fc41c9805a0f440e44d0b857a2c7e16f8b1e8f63169c68584e088b3463401680790ece1d943b486c70e861afc7fa901b07ba0f6c22c85ff08aa4bba0e0c02d0202070483841f9a056010c8a682f30d5e07140fc46b5824637aa0e4d05b0f62020436486bf0d8a17fc03c804320e6417435781c91ffd0706021802d07a201e43a587430d864cc482e914d038202ac35a4fff81ae07e27ecc0b107b53ec620a852708813e6e29a841508813b0e76a84ac9d8314ac26e4ebf857a2c7e16e829496232c7c588850d1631351e0168129258a34be31c8f508a83097c8d641f983f215043894d1ba006416a685c101244d31462128e4c936700b4073854f2519171e3a0874b1cf21b0c2e345d180c636722e3d14d214e1f9a2b9ce790fcd102e25c815b2259039e32b85ac80c7018c21185d080c726cc03185d10ae600b42e38c510816342c08e80870d8a039c68d8d768c6718cc2cb4d1b9cf2012c83181f1883e3652073c02d1366171c03185730ba231442058d0b023a021c364874507ba153c1178037261e10542938e7f00ea039c0f84d0b805a305c6f1804b01061b1473c841f20c637ba628c5c70ae6314408e802d1366021c3648745266a0f72628c79b1a352b2606f817320f526ce2b989b283b744e489184b31cfa08040ed8ebf2489276614086b3850a037a2b9c57300c64c5c11782570d66153c7b489d91386360a4eecd9513b710946bb49d9a57215ce0318573263a41d420a85d09387105473f498f8b9e3fe22b9c06300ee00b41e885d1263a102c6608c051aee045c83087b10892318c2298d8d026e3b0a031cadb0ba2108c016806301061e6c2e88573083a263c0219022931f430c6124573883a01dc14b802d17d215cc67047538c620d2a3a7c5050881018e01682410b8e4c5c08b808120b61b242a786bf0dc2035403145d18ba2360a38ac0830d8e1d9c3628e792056177e7408189086d17462c385c680c7018c98492aa8b8f01dc660437386e610e22c6c257026e40b407c4587887215f63b386c71e5115ce628874e86e71d9c3b287690d8e39e435f8ef31d02061482e420b8c6e0e7c1a5409d818a03a203bc07704160fdc04e85730513013495f809f02d63e6a04ec20b07ee163403b81830b160f5c1408289050a15cc02c842d20ea10a41e7857d013a441c76085c70cea493414b82ad05620acc4e189dd13b2263c17783730e29027603b85730b0e038c29b809d1f89161e2c583d700ee082c1fb857320ea0f3c144858d1d82171c2e889db05523f3a2b9c0770416108c96584292599082e03b820b1ffe161c98e85728b8f094c685420b80ee10bc03b84230415161e21180768417082c98845738d6600b485a858687530f0c29b91ba8417367c03b842304150d061e185cf0581082e03b83a9085215cc12a8d5d15b635dc6c18341041515ce03b83a908521634120825304aa00b468d8d31159234bc6a383bb0b8e47ca1d4c58d00ee0a5c13a842307ae10a420b857f04aa094c0c18d5d15b636846c18d770776177c8f88753112a15cc1b983a89f371f1c7e74f2195b60fec6bb458d80ee108c6c1867900ee162c1eb8f2107ee0fe4965804d085a10bc214907525864afc2e88e2f079e4c7c2c64f219e424ae279bc42d1cb93c8603b82531e42038c83b8d049e4319e403b858b07ae10a420b88a1085e1742777c429082d171e10a82ba8a7318dc7de443f85ea46621a0c21523e1082e1db8f3680ef082c1fb807724ce082c1fb8f210b8a3bbc03b85350b8e10fc29c802d00f20f445928e671e8615fc1a086cd0d8a37d438387b904ae165c25f885e9e43171c29c8e67087e14e42e38f209ddf171c03b820b07ee14e477785c5083a2c941fd8e3a9ddf01dc2e3843f0a723b0472b85351cce15fc7774f219d823f62777cfb10b293b062aa8d469a8b3efc7778fb88b8f3b0410583f71a8a171403b85350882171c21f802d1e422c8c2bf8c949e4310fc7a186cd0f723b0431a807704160fdc29a84410b8e10fc99f4ec19b1a082c1fb8077083a35142e285350882171c21f8ec10c6218dc99d813d15e20fec6f14ec195b60fec85b8e389a8b01dc10583f70a6a11042e3843f2082082c1fb843f00ee14d422085c71a8a00b476080e31f9e0ae40db8101010e1b343dc8e55210634da760c20b07ee10fc03b85350882171c6a28b131caa3b0469b4d45805a3c84080813d010e3e6c36686c90afe1ee43a28d4507be427c2cd50b79e8639c47de4fb1805a1edc3dd87450d9e0f7c7d8808683e300640f88f6904ae4bac97250418c6a41042bf8d45216e166a820c63526453f662bf90b70b293e6e01680870d9a1ee479885950c6e155468d4f21a67618c485b859b1f7a35162aa8d449d833d0c2bf8f20919318d47de40779b06082c1ff807707ee3b0203bcd83087e082c1fb858b07ae0fe41ff83cf00ee4c7c4648b0080ef10fc01680830d8e1d9c36487450d9a1ee42c583d7079e082c1ff83f70a7201dc2aa877708a63e6c464c0e310c201d415a88c89f372c942cd86310c6e18d4578932f1625) (ReplayFast.packedGroup 6 0x15f49294285828641d42098143018a01344e18e0282e700e42098ee28287108c3598143009a0aa20a1c1730d66050c4ec842f050a10b45e549d982e61acc01c8143085e276414284131f422d845a88bc501463f3422983e293b31acc01c804d082601c4037823304562b220b9c6b3009a05cc154d2bf055105ce0a18173085e3cda0b9c1430d6605cc0a1842f198905ce01c804d085e276479486c50d8e39d43b3862d24a60fdc0388ca7046608ac0b9907b161527662178d868d67050c062842f1c35171e082836593b202020a1c04d02864afc66182a98072104c7db41438286330c142ce9d04ba0efc02684131f423d940a2823304560aa40b9809e8287108c0a18b8682eb146421d4143828603140ba842d1a4e32c469f803908263e8428783e31a6e114c93441759a62050e3598241018a01346c18285013e10b4507803908263e84882807107ca05d41c583852452050c1b285c6850b03140268281050a2c2c6b546b3970e1acc6618ce7009a027c0a5842d0072104c7d083e5220a0f8c0ba838b0726118c4d98c3f0286424440585a30c5d339e0268281050a2c2e01c84131615330e0628d6a8d67108c3598d0504a62e1a359c6b31a092c2e06f806e8d672c2c6618429046610b4115857f009a360c68d8bb307a61acc0b98ce7013d346e2bf802b216a0fdc0418fb30d9a153c8674ce785520ac44314cc3807201342098070996f2eac1298d26961703142118e03085a283e5d58cdb1c263ca44ecc50f222502d60178119059202d2400c2c903a10ad63bc907e818b0ad474c80c4856b0ad468246b397922d748028b4c856b0ad406286b3006a01347fe82a901191ace06282b5009a00d47938ffc896f0fe471c42b5856a0d462178d9e856b108c0628035009a20041fb8071045601bc35983511002031401a804d07ee01c421491a70afe06fc1eb83cf045608cc037809f085a023412e82b523fe27641e88ce71c8a401425b49d98aaa0fe450782c91bc52006211880125c6360a400c3511b390e5e01983968d6b106427d46a78e8a0f7a2c3d2df17750ea628a850716b503160628b8686a30314174d12f170d0ab68ff807485132e7c0838b5c818b108c06282e88323049435a40c59b0610bc1eb8191018a10b402692bf01c641dc14482ad018a038c83b83238b8e3412156cd83018a038c83b842f085a064402692bf07ae0ab4144c3b724f60a2458583228513172c14442ad9616031415681650ba23f8c19142ad818a038c216804d161600b403f8c630216021c364874507ba0f6c2a784530d4e1e8c0a5809f0752161c15681ad036a0d442d643a9875216a2353c4b91b29174607185371f89161e2e580e3085210b402683bd05660adc04f85ad02d606940cf8eb909ba12a423f85e51db515062958a5c8a770f0c29881b68753169415581ad036a0d4626b8146818b0314174cb0b0ba103160628b0b05d20d44216909a86a33304585842d1c610ba61748d830cae330c1208b0b22c60c0e016874320350ba66618b0b196e37aa144c64f0a824a7433b86a9093a1a9a062d07713b20312109c5290c9a1aa2062cb0b085a0a24661842d03222c2c062822f04263302062ccc304820134216809f08520644585842f05760e1466080c5042709040168587258e379c84d80e70cae153c86483dd026e1d0473a92ae818b41dc01b80c506060d4410982e886a315e4736428980c6391c6788e5b24a63ffc3b3419183220a246c18b0b1f9e08cc68d83a90a560c8e6d091d31b190a261448190855f03fc07c812f06390646585832306a233041578285050200b46c180df100222540c681911e190d46191828505023fd2191c04d085a027c83a8b0b0a760d446618cc1064638c679486c70ece494c6ca432384820f5c9638de72136039c9598657253a48a415c836725360e2c19143518a760134216809f161601d403880c50026330c12082bf0576172c1c2919102f60d447128cc12136394444e4e258cae4c2a661cb0b262114ee216842920ea2c2c0318e250a76161c6614e2599e200b408b80870d8e1d9c7238e2525ce43fa712ce2524a638c232ac6512615192e32586548a7748ec6c243518a76125409b926d06a203f2728c5151ca13afe88980829a370abc8dd4b0b884610a48138d82956b116c6c649b39cb6329472984af0f451f3602190588e3f08b411382e8862f059c18b93068b8305343e691c6838307042e045c7849e35722e0c4491b190db62598e2883f3112471f41c1838217441b681f91f62360a0fcd2b90ba207041b6904103f217042a7905b022e048c66845c1848232dc2e085a7045e07b491c86530e3e0b4c0dd8ebe86db07e42e68d83005a42d421c82410ece1b1c7949181136633420fcc5c703f23e6c6c141f9a572171c1b6824103f22ad40918d1a956b3e6c6f345c78b9a360c0fcc43903931d9c36387430a5646fa0e0cc0500c60a5c83985d1180a07040fc8adb00c60a5c02181c92046048c9598cd083f3018c14b85cd0b8e2c2c67381f9022e07222e3c02d216a10e43b387650ed21b1c3a18e790d7e3ca41ee91bd1569070603182970382427c2e692b30b8e090483945c7805a16a42a783dd20b6171c0918af0a13f2c2c0fc81c9266e420e32b92a28383018c14b852b038241ce0fc8ada8383410403182970382072456d41c18246)))) (q (q (ReplayFast.packedGroup 6 0x4840838c9a920f24f44938337120d05de1c2817687670e1c97c4207a322068c1d981bb040d08461c1821125f105de07e8176a6ab069c07453539e3a03a29a8c0ff02811c86091810d0e414d3e16985e5015124d649589310d0224d2486c95f125a0cdc4864949929240ae0e08c1c929f4b3457b4949804240aa478c4c9098e22a238bc9c30be21c5a473ce3f178238a47fb8e0a8e2f1c5c30948e587020c72140c28111ca252427b895891cb13bc276894e8503239c47284eb11e1015602a8281013d4d3617e838105a6178418e534ba69220642618814a693208c45884c511894d1e02a809ea47318fc093845b128d244e485891309862422103c2fd05a603a430792388407081c1014eab8e5a3aaa698c3f71a614d1601d808aa687038c20980749f5f014c0718faea68312bc99fc50722814cf60718053081a450a999c6351ea10ad615a84389e1b0ff478653298cc637d2992c15521a9418e73d9062a64700b481ed03d20c540fe013903f1e8546660a6919901294c860aa90a0a63f034c255531d8e821d1473c874d0ed212cc89184ed086d26a60ec89a88407080c00e514188b645020f9c567068e17b430881f29f630fe403147b58a62193426f41d38a2a1ed4791416d9f620212068cfcf02da3f3c07181b51df20ec403780d10f8d0736012805c8007074c00181cca63734146e4821d16254c5e20a8ff887930b8417283c88ad717842b543a1874233c298ac5b51cc54c460aa930f829a327a0e5c1cb1a0908d617182dd04694c2e2e08f229f0f01e47c34ff380423fcc89c523d80964c22739d0371ce6460a8cfc045233d3fae02f93130d79037e03a807100a2037a4e8c6230c82273e8aa831293530bec91e4979870a06940bf49778d0626a24bac975139e25dc27b89d692eb27444ba84eb12f1274627684ef13a1101e029840700723fac03884851cd60a1a984d2532196418a982c0d520b94c0683190cb25413a1e012821d1d0d4bee01c840700a601ca979caf12053087468246efa66a37720a7c14f0ddd357e29b9028938f271c6af4d49848a3522882d12b22094b3698292cc8f27147c87e41b98a8a06e20e1c02f0385154e2a98792a5cf103c7bf52e582aa3f9a96fd1990fad076e73c874d03b5433602190cd23194b2e03d8e790e0e002483146ef8c5a143c08180d50ddd40a61e090289d5f0f4c8a24d5f9d5e357a963c02d07f242d2962cea7215d17063b385c10ec94b0e012821d00c14afe37d8160a29f08748a752bb8872431482e52b7880a3dda38ac0210e290e5e1ff8396a55f08748f9519f87fa467a384c57f0e1241fa955d07f1e0a1f5a953c4410b3e3a7a951c3f708913dbe7b786d6a537103c92750178072405a945c6350c7e37d27edc0131fb549f612692f2a4d30f6442d4eed9cfa3bb48915267849a41228b9d1731c5d495e009801700e148ee2bf8e8e802b006400a80709a7309141268d38a44f0e0c1c781b49bb72e6c63b8ef11bb50a2e07184150a6a01d414582e1061212b42558ffb889646a2353c02d0d4e021a158c02d1ff60f7a145c0e3082a01d429a84410562081491d9227227a0a2a91dc383071e3daa903d2071d09489e1589100a127046c849520d82b63fa473984b2936b14443318833136a231a762c1171d8a3ca2900c135077d47de09a826124ed410e32690429ec719347b1476b8a0e12bc2668e910ed647628e9c54f2345471e0939300a37f468c93b85a309c51abe01186aea37b09ec15151bb8a9e169a8d6c2691209469e94e85a4a33339e43b292048b831bc473c85c08f7b1b1473c8fc70f7946062bf8f74a2db05a48924f958a2a48143b38f491e063e52089c1131de5438e01080869fdb04cc9004da7829a12ca492c53d21c5247e48f8249048a345a48fcda7049e343219ec96712c61a044a9432b867a0cac492891f06522482492c33b065e24926a4c24f1a9103ce06380f31fd944b689692b716b944b608d8117178144460898080a21b0ff486f5105826a14ac7a284e124fa4a9a867c529245d42f685e927081df1bc407740c5818a0702864c65725f5430e09c91caa16f0ffc21c90cb1f8d42be0a1806ca14f04b47aa509f8a0e49a284dc7670eca1b1c73c87e48cef19dc352507b87f24b8a83bc03524d541d61ff92e291370ff482c487990f2220c199889aa0e742bc7b65041867e0cb44ff50279cf61b727ffc767221a1d927fbc3f903810dce01083fd06e5200601788009feb09740a24fcd807a42127e2c63f23ed39c61ff81c08b3339c42cc4f0d80523c327dbc26901213ec6738907e9f37143c7094f2787fe018a359c1210d653b6e01f90849cdb3ef43dc876d1f0939467fb9108919f233c3b2475f8ebe1daa6f5cdeb198138c612e8e9c9bd7050c6c18d3f99862b6a69bc3f7249d34c622992909a4f0bf497246a78d4e1b225e5c5cb1795346e2e5901499cf1d9c3b486c70e861afc779916d2381330e1fe804520b21afc92b4cb18a9e16925e5c64d0b4d082e08c82c904a218dc1054bc587fa430a5b0c3fd1c052b261fd90c2941f0fac79049d98c6a4cf239ac25d0266023a105c20b0e6a166a4e1c2f504451ace31f84d2850b182c16b4143828641dc071814320ea104c1428143018a3a645d54285828641d42098285018a0aa62168e12850b0a140628cda850b0a140a1907507ee) (q (ReplayFast.packedGroup 6 0x273c321419185fa015405482e3078a069c921881505fa015405482e3078a069c0d58363066e0f1c0d1934d03221a5c40f41919032208431888ef03210d8e19b805501524d3417e82e3078a068c1e381a70356490c4118693103207bc3f6433785fa081e30382d281533b3405441ef902a17d441041d9809a027a0c8c8310dfe2042083c249170d02a60ec820706c6041c97c838507664d3492182fd0152428c0f78337032224b44748961128225744a884ef11de1c820c8c33703de07641038363020e4be41c283b3269a490c41286e7126a123c41e819112a923c649f868712891b9e921810703b2081c1b183370dce20962f985ff12891b9e921934d07664be41c2810703b2081c1b181ef066e1b9c3f6c8111062208437fc72110491b9e49f85ff10621fb2247c96d0dfe255c3908968866f07bc17e80a9214607641038363020e4be41c283b324864894251848f1e3e140c140917f1c2507be0ec820706c6041c02a86e7103d02a60ec820706c6041c97c8385076601549a688f10a9e357419b80a90dce169c4b2890f0b22271c5cc40a9a48602a42ff84df03de23e42618d5091f324cc4b686ff0e4225a46a9848f0a050cde9a6810703b2081c1b180551aba490c05488f904920cdc37384df03de2e0c26188228e431a04390433792ca0cdc49748f9820e07641038363101523de6d48b7b1be123ce41188250cf62082478cd5d03b2081c1b18107269a0bf4486860f05a523be2fa85fb12d122ee3f7922a86c7069c0a0420780aa490c10388bb034e0d8c83683ca91db164470c41098532042245dc207117606ac69348bb840e015492183cb11761a7c37384de9177081c0838055079622ec29489529177081c2828d26868f0bd48bb420780aa0d1c1e581a7040d20f6343867d12d51c7e6f38aed07fa375a37fc95711de13bc4b641ef925607bc4ab434783b23ccc0a28207a68a47fa0ecd2f9070a0ecc02a934d24860e5438f81a706c6081c8ff8037068e136c0a481d909b6034c41e8415091a3a9c28182890dfe37bc7228e4d19de3e5472d48ad8a16141c664434780aa1c7c10381a71e36183c9218f1d07960d8c1ca86a30a52148c2d2834683b30764046434781a622b41a346ff9b52333c6e88dc90dfe3732456cab5115920f692b80fe8dcf06ac37348319032201c27788248fdb255449589590e43184c3f6922a8e3f4d3497c838501f50d1e6ee8cdb1c26382c37f8e18820f4be41c2934d020203ec02a834703560f2c29483470356041a38bc58b04d910fe21f84c5098e293221fca49099229621a3c10125f20e149a680fb0202349c8ff934504190aae08088f126910a2614482ab107a13ac418433d969637ba15bcf831be90aae27684ef117505ee0d1838502f50a0e17e934e82ef068c0bb41ef866e242a0c8c67b12b1045620f80dd884a105a02bc9650cf6259a02ac1ef0322045402a8297269a490c17e91ff05a63b340df85e50bde1784303860f068e0a0c24f80e90762068c1e1848d01ba1c7c0fb805705560adc4b488ed129a24444ae8955126216443119245066e130c3758644856f10fc47b88ff11e623ec19b86871be90aae49f894511f2251c3438716850701540a183f71ad6089e0e08b8683df07bc0d38227028107be0f782279d3247fa103c2fd26a907be02a8227093e07bc975814883df0bf4113805501d201ac92182d30c1e181c8ff8115269a015c10381ee80af06fc14b82ab00ad089e9a6820f8346069c07d41ef81ee40b48ff41bb837607ba08ac101022a06ac0c88d27269a04540d1820d020203ea08acecd022906467f791fe822b040492184e3020247fc7f7912c80ab0bf402a82d2821307ec21f405790122054406882103f6270c17a85f516a5015602a860b0c1e064415c82b7269a490c17e91ff0212081c78f8fef205a03dc1068057120e04546b540579e3e015a106c72103cb2e7c0928de88323183c02a82b9056e4d3417e91ff0212349c7b481ab1cfe03a208ac90d07b202a202ac05523fd02a64848929066e251a02bd17f1bb9015678d860f269a490c17e8f1f022a04247f78055035624e202acf1b0c1e0bf49a68109022a490c2f2893d0346015407d80a880ab0bf4921934d1e36182c303860f022a24f40d183b125f2015438f83c3088204247f78f1f0bc2034c07b820f1cfe015c0f282ab0b4e064419e82271ad506464938283041a01dc0c84283838224da0f2c1bb057e079400e4057888219c414182bf03ca015a107c2fd269a3c6c30781092486045449e81a301ee0ec497c871f0882034c0088051041e3da412d893a927b04247f78f1f127344b45b042279bea399491c8e56822b490c78f934d05fa04246938fef035603a40a1822f24ae05dc07c810516c104260d380e9045e00dc06f92571cfe0e147b4825926a1015e7f783b30e3e015c02a8227057e09040f38f1f1272239c5a68b9f022a042249dc93b25f2089e1138057057e253c0f383e692773fbc49b89bd0e3e4be415f805503ce3c7c49cc1c112922bda49bc93b16990a2646388b309ee20ca106ca7507fe2eea088c287084e0832082c10505122d32082c10518f604746204105822204146684109926e24f42618938820f041c6688c7b021237a2083c107188204546764b61a2fe35aa4a7d2cd129e2d846fc4927990e382c08a8ddc820f) (ReplayFast.packedGroup 6 0x83e418820f1045117e2c8863508be06460c88a4b0992256a22fc3af16c6046c40d406b85fa01540348089017a065c074935300d610fc22f85910c6a12341d784c387563752246c05506ae0d5417e819701d21f6c9a98089091a2e3c0c8845b149512361ab83550fb60ee45c6445f86ae0d543ed8359091a0eac22f448d971e2d5422d811b128d117e97c81f706ae0d543ed8059069a0d6414182d90f8e0b5400985ef01ee11144b48ec711fd111608d8b3e832f01541ab835903560aac0cb43c59d62091c5b2419780aa0edc05e808903ae065c5c191e50889065e02a808900d2075c1aa8357011e065c1f08ba6832f21649348860817b075c0ef8055017a06ac1ab83590556363a05ec08900d2075c0ef805506aa0d5c1a68359072a0bf406982c701d24d4c03587db16be2f0c5d6845f0062116c08d8941017a0f1437085050e021e140cb92f1029603ec5a7445f96be2f0c5d6845b02362422222cd51048e34021f3c613040f48cc32141bb8052081a044c2fd037606ac074805506b20d5c1aa808907b201a40ef91d7024a208c40d917f11d90f66433880b0992216a16cc3ab0f8e037a044c1bb0356075c02a83570112206c08b8cbe81130bf402a832506b20d341aa8069011206ec1ec81d703be0b6424688d685b317cc17e8055064a0d641a6835500d202240dd83d900fe075c0ef84c3049a094c2c888311162234c16c86eb0572185c17a884e85b30b6478f8dae87b306ac432885910c2219c42d85f307b222a433d886910c6122477f885d0572111441f845f05ea1dcc2fb41bb811201541aa8357069a0d6419281bb098a2194430886706c7217c3438363107906ee02a835706b20aac0dd43c5928e24a44a288f124820d8e919910285b3210c6884283845e01c20ddc06903ae0d8c0dd83e71acd06ee02a834d03be075c03483631b1e094c12682d901120d5c1ac82fd002603dc3cf81bb19060ee414183c51c211e7e78f9353076e344216cc3630112075c0ef805506ae0d341ac832505fa068c1c282d926a6383216cc2530f3e0b6440d479f8b22235c45888d30be61bac309901d0cf20bd41e682b9109d1bae3ec87d30f3e1dcc2ac85dd08bd0b6645e88cb1156222c16c88cc86c70224034805506ae0d341ac832522fa45fc41884c30b22232c455888b05b31a1c2f8862306c61fa43f187d50e5645dc16c83108987075c0ef8d8e891b16446c7408980aa0bf404480e9075b0eec75e41bb9c1a09346d7408980d201ae17e860705aa01541aa80711d7a0ebc1184069894601541ab8359093e0aac02a806b076e01a41aa83570112075c0dd8f1d082a10340a188e6837701541db82fd01d101ae02a81bb075a01541928359069a0d5424f848d06ae0aac0dd83b30dd6224c0eb81df05fa01a4044884301d201ac81692f9070a0ebc281828901ee130c64c46eb90ba219c42a885f110e20f443487e309d622ea0ddc05506b20d5c24f82ab1126075c0ef8355069a0c9417e82e30dd601a41e680890cf206ec42188611153219c432883d0bf21e0a0ddc06900aa0d5417e81bb00d603a2375c05506b20d5c24f82ab112612340eb81df06aa0d3419281a3011e1bac729824d178120a61268d8e8dd72174433885510ca202c42d885f1052188c34390f90dd64912034c2fd00d203a2449c49f03ae01541ab83590556372221fc35706b20aaa054c43f015113164898893098a2752449c4c9098e272a443c6870cfa278a421cd391786091c5b844c5898a273241ec86710aa21942f88642906322c446683d9114920b61268d54904b0e144bc81430799205693e8eb083af01541ac835703ae125427147ed845206ea0ebc05506ae0d642704067806e019c0eb47db806a02423ccc79910660ddc4444799906623144618889118e03b42f8867b13a11e360ad911680e300dc7b48070875b0eb497c46ff878a0a0a155c2ab2695130e14183c50d2e205440c88230986395a34bc10f02162f1a1e2c337067203b440c868710450ce6448868711110cde419868710750a0e410888f01da20e2107c11b16ad081e092910b209a02f20efc05506b20d542d641a787fe4ae20c8c1ab0d460f32054c95f1282130c4a84055815206448ff81df00aa0a0c1014055a69a015417e80a905c6083c1e241919d9a0bf4103934d066e069c448934d111e06449a683391085199e31084ef06fe199a19cc2fd00aa02a417183c503564d34444934d00aa0bf405482e3078e0f140c181a3099220b433c83470fb61e6428d84ef05fa015405482e3078e4d3444986971119069e19b82fd00aa02a417183c503220f1c33c81a3034e13242fd83390c460d8c3f487e30faa1cac39086ff00aa0bf405482e3078a068c41c472186ee3bf237fc34722ee0b6418980ed104d069e17e805501520b8c1e281ab118a0bf402a80a905c60f140d1883b03220cdc076934d00aa0bf405482e3078a068c0d381ab2486137c26280fb18bd123e07d8c6e866f490c45882fd00aa02a417183c50356490c454819105fa015405482e3078e19e41e281a3269a490c2638337130a28a41bb80ed0672188c18987310fd60b4c2f78362866f064426382fd00aa02a417183c70cf20f140d1934d248617c424783368dcf43dc3f4448f8cf2131c2f886150fa61e3444383638672190a19bc96f132e0ddc07683390c46))) (q (q (ReplayFast.packedGroup 6 0x110c1eb846a81b3030406c430f8efa1fca17fc60705fd033e07a8f068193033c06442fd9d9e16aa17ac63f1f790b6682a8565201a136413342c788a6474a159c13f0cae1382155c13f2395084600980f8841f0fec8dc42098afe1d8a103c4af0a0e1e2a0fbc49709221ab205bd0651a6202da0fac4bf1d5d07be3318511131106ee01081bb0105077e43788730d0221d20ebc27b240d06ee7bc81f483470ffc8fa41978a7a1e9c3b88558832308bc9a1417b82720efa0bbc2750f8102fe4408327112102f63bc843a80d70dec05f872280d30ffc95d406780863f4a02bc5cd0b550156033805505fa015c8f28eb680af01540d181d700ae01a403380bd090a0eec1ab834d06b205dc37f835906aa0d341ab83b7077648a40bb806b05562e0c1558325091e09340bd88d71122213c458883b06ee0c3c17a85f50d7105ee0bd83390d0e17c43118315032221220bdc88f115e188c18a85fb22aa1912035c86700d621920bbc2ab1b2502f603382fd1d6e06fc91480550776068c0c181d700ae01a41aa8357069a0d6419280bc82132b9c0928a6c817b02f441188211022202440b8807101617c417a80c306ee185c08487d1101a1c8c10881fd103902f605e8889111e224419c84c70d2e03ec64e40bd817a20cc413883910760cdc17a84c7040d02f6076837702f602f40bb88c482f722e40bbc62301da1c8439787d502ee230c462884905ea17c430b417786ee02f442388b711720bd4343861881d333344568cca811300b477b83de80af019c91482fd0356015c24a805506aa0d5c1a6835901d21f6c24f84e30112495c07e415984a6367202bc05700aa0d5c034882080af01541ab82fd035605640bd819711fa01541ac835703560bf40ac817b032e259417a805506b20d5c03481ab092a0bf40ac8383079a065c1a6832500ae12240bb8eb509ca250c4a5877511d5015e0ef80570c2a24bc3e9896706f23aaa0bdc05506ae06ec47a805506b20d5c48d834d122a188c03489190be206ac0ac832505fa05ec3e8872b03de0a5c1e6836f062107be0d5805506ae01a448c8359123617c40ac82fd03de3b1c02c80e883df0d641ab891b03ee0ecc48e867b09864be20ddc49500d201541ab834d06b206ea0efc8ef0be2251a0ddc3251012208c0f78821102205ec92f8eac832f0e0c15983cc83231cbc3ea817b85ea185a0bbc1ab0a022094074415982b205dc34c86a30cf212540348055069a0d64192819703221f4439587ef02f61324532820f146505ee5298a270c4e43ec915872101d613940bd8982832f29842648a4e8323015424a83590d46064433c8612832317d42f88a5082b3015419283570cf20ee41d786a306b20d340348699125e258c4b389650c4605643e8819082b30de439587ef05b243ec9158665122e03ac27285af02f60a3447581f7040a056447e82f50e4506462f8861282ef1a8c02a8357069a0644497819103be1a8c33c849500d201541ab8359064a258c4a1896502ee23f20c8c0550cf20c940c88197041217ec16386230c861fa43f187d50e561fbc39086990d4619e40348055064a0c4c4c581bb14c50c4e33c861485b30dd418842c7832e08240c886990d46015433c8069069a0c9451a85fb0c4243e43f487d50c2a28c2104c6a300aa0d341ac8a330d321a8c02a867906b2082439587ef14ca083e02a8359064a189c39090fb245603ac272817b131908260cb81910d46015433c806906b21f441a38a60832f064434c80550cf21254034834d06b20c941048a2b14ae29540cb87d1247d065e313872b0fde1c8487d922b032e261a104c6a3092a01541a68a2703221a8c24a8069149e015433c832505ea081e2f886e70c8506460ef86a3092a06444d041dfa452019a0c8c05500d20d341ac8325032106ee87d922b032f03ac272817a83231a6435186790a4626640c880eb01da05ec4b889730bea0f9a0c8c191135e26c42fa86230f0643e20c8d0fb0c4e1cbc39887d50fd643e44d685f50c2505de2fa82070c2901c65c18d51048a3402034c0670946015417e8eb700d201c407440a98c5e159a044cc3f088a2d240818b5880e307a491480df075e3af2034c3ad00a9019e034849b00d2457c02a835505fa019c1db83ab01d202a497c406780d2457c0df845303be01541aa8357069a0d6419282fd01a6414c044806701d21254242818303460eec03840bd818613b40bb4071858e01c405e88c5112220ec45c84ed01da0ddc061817782c21bec37c86fd0e5a11c42ed8720817b131c45e883310be22cc44488c30be6164407683770186188c3cc831307661cbc0fb87370e4a155c17a853d1092082445f40719036202c41188211032164434381bb17a9019e02a835500d2457c30881d7093201c4033844d1f6611aa054c0370fd902260eb81df015202244148d50815301541ab835500d2457c82980a8811301541aa886510c20d644338069069a0c9404440a983ae2e0a044c49506c501ae343885e80d302240eb805506aa0d5c17e819701d21f6c5e0805506ae0d541ac83d905fa065c07480bd00d201541ab835900d60e140bb820f0b220644054420f80d20bf40cb80e900aa0d5c1aa87db26a602241ac820e82ef01541ab834d05b2050c009817680d701a417e819701d201541ab83550fb64d4c05e808906b210fc035829708be) (ReplayFast.packedGroup 6 0x253a0bec1490c5200dc2ae85650b46167433991dd07da22820a4c629029219b43348380829318a40f4803703c600442ae85650b460abc0a48291070e4774171817c855f1a4475c82dd0521052633586930c9a193c27f8629007615942ce854f08361f7c0a4417d908a216443d88a302fa22520a4c1e90076004c2d1832b028e05240b482ae883737746f4904f173d0fb600882e305fa109c210894e85c70fdc171866d083e15ec4a7847d07e90e06855842b0ce10d9e4d589770d0a12744d14361a5223a7c229854f18861342119c24d03ae09ec0008e9481bf037c119822b1f262c2a1add0631e51037e01c841301bd0c4e7818f490a2618d49958fd4861f098c93b43078d3a0c12169c36113510b4623284de85734594042428b9df64b3a138c5650b5108fe94e90ec83c309748f741718056093c04140d98a26131a067cfc704f64222054c27b1add014605480e3082a01d429a80511d3611040da82b9083a164c7c9806f006e08dc1739017035e172420f8591078e11fc1ad835d0bca17ac065c56d0b5902a66ce80e30a6a105403a80511d3610742c98f93202e162c2108535082a1104071807500a2164c11f80cb082a038c29a8fdb088201440da81af00ea3a6c15c8f93015201bc01b914314be051c76b83c706361a7c350862f09b60f3c255844b08ce15342f640cb81c601d40da82b9098502a6892812f055e0f1c2f485e10d4247ea028c535082a11040718075084609c425383070956164422986050d361a842e49107036e040420f80cb015203640b8823705c601440c09143025e03d413983c5019e2e7c30a86ef0d4d05c613880a901b2105407180750a6a0c1c22084ab0b22441c065841d0b8608fc34d84a70c0a1a540a58a5f04620e040b3862f02e215342f68461083505c620a853501c6110403a8271060e12ac2c89107019608c41c081670152036420f86a1036e04042e4869b094e114c0a5854f03c207748f7836702e226e45cf86a71bb505c647b89c704962de2054c41501c614d403a84410b22441c255869b0d2a0c1c2538fdb007249cc80b846304063e4c11b83810151036620a80e300ea14d41388307088212ac2c89107019610742e1823f0b921a8434d84a70c0a297c0b88df101b2033c2a68381079e07740f089b9138e17ea065c2e70c1e032a0b8c41f0a6a105422080e300ea09c42c885c909561a840db8139027a04bc5e79107029617c44d940d98a6a105422080e300ea09c420e85910b8608fc88385c909561a8434d84a70c0a1a54183828b030610cc02c8df1019e0e040b8862f0bda118416982d111020c3c19382eb145a28bc51288dd01b20fb40608312861f27b45239315147d0b46168830f065a2814504931513c90c3e4fc89f713ea27ec46d8a0113fa0fb4060830e85a30ccc19f8a21143628744f38a190b6a13ac73040cf836e01d41188f9305a2450c13980cf137d09c606682710bca46a21e2c815078909c6066814b0a6a105422080e3084617bc2e185c9220e174c30e84830d361a840db8101083e17cc83685f500fe107423f85e91ee6184c13889c70c0e185401686170bee3cc47b38de28c2f00b404386c51cf212cc602461585a626e46ac461380720f8a307c037046d181e6f8807f01c606dc066847f0bd23dcc13889c705fe26e22fac5f30a6a105422085ef0b9203342e191070ba61874241869b0d4241b42fa8d9c8bf709048f78b888beb038c29a81b7082a01d416985f501ea059c096823104e226fc5cf45f58296051c20e8f9f0837318c2fa85f71ac6106c6b945f78afe35ea20dc4b507a201f420d45f580fa0f4c6c684b51b3e15fc20dc41b0de63fa22f9c41f01c614d42f784150882174c35081b70202120c30e91070b9203340a58075084604e4097813d03020b8c11b803707c617c45c38c630be600b404386c5243230ac7269049193517ce62c85f31de238222f9c4b50f4517c65c3882d1b39174e20a8535019a038c2e945ef819a14d420a80e300ea3b542e9cffb0959164e29a82e305ca3d3c2c891a90bca112c7614591894e3c04255438187020e2c7b540bd8a2602f47ef4567a46247622acc465265d1496298922e8a4715543bb8f3d0b351406889904a89931434263d113236d131673c857f0e0e002474544c38776174a25fc4e109ba1184325410b8216318a251c0930381127e32b86510ba5123e8db8e7b1d151236092810b193512263b3824106050c2617082dd02fd0c1e1838309095511d620c859288bf12bc31a9056889b08740128346888b028c25a845b20221d043a38e750cc23a44890444387fa3c8a21fc13304ba49da21ac38502fd10061ce824305450a1e3318fa50b7a10642b884f908da0a1a1f3c45b099a1e143a283d9a0063ee21e6c507095e10d21dcc41301a3149406842838a0e12bc8ca4015845e0a0c00a807503d6183c78d43b388a649721d7c24d20fe1ecc3dd8e790d9e3a2c00091b6875b141c8ed43ab848e36a21c1c24706f30874904437787fa407a1bac3ff22b10d8e1ff843886b345248c14357a306056c25c80a301df03bc3694355881e3dda1a6c27b0cc616f21a3c043229a1b4474543399d3a3fd41df433784a63d0a18ac67d0ccd0c16182861e831f063c263873d074d0c3e2759237061e11d2165c5fd067e0b2a189c6e90dda1b8c3ac84730802)) (q (ReplayFast.packedGroup 6 0x3d6a222c3d32551106e0ad8c4087e7042c5cd810d16850fc6663810318d10fb665b8e1881532fec0548d4a85d70b7c75042cb85d60b2a1e3c91f17362e3c1218b6a870b055482f4381849637d21b3d0070ae90cae0108f1885c71704902422384320884013837507b60f740258f85217a43d43b287691e4a09e473c874d0d7e0fc43d78fbb1d0101ae035871104450abe73d8f4283d30434018844483c734141298251173d05f6232918e8293012c0aa8095022b41a47af40dd814e477204dc1e90c9e078c04d85650a9e045406e8de902460b8a06ec11503c600dc01d801f0aca18c42a780dd25462bdc0be8e0307ee06fc88584211c3605243de8c1c822b07a4327809b00761594318854f17822eac5cf845b024e0454257832a83d3078c1fb809b0076007c2b28631055e2f045d58bd308b607a4195c0dd17910abe15781e307ee026c01b801f0aca18c45898af7164a116c0f48b1b01bb107c06e42af83c6026c01b85650a9e0abc17191971c3a05242b281e307ee007c0df8631183a020436587bd1d22386c7a8842b1c250b8e1fb905b1c150abe04d829f824a36320f4c4af0a1246d206ec565006e03740f1c1e90a0a026c01b803b003e15942d1859d0c62153c0f1829f06560abc7058b1307fe45ba157c17d15ee0abc58d429f83c6026c01b803b003e004c2b2854f053d078e0f4803b0aca18c42a781e305c60d9c20f8bba86cf141420f8e03024a116c86d8fb885c7078c0f4809b0a4238fa0f1c1e90a0a026c01b803b003e1594318854f06560b8c0f183671c1610747148ac90a6a33b21b3c5050656413c70984af024a1e2a195cbc117562f24257845b23663ee2157c4af024a0f9a0f4c09b007615942ce854f03d20aba171ce3f1c063914092845b095e0452157c2af08822eea157c441055d0afe5dd82af9c7e413c70141e9813600dc01d801f002615942a781e9053f078c14f82af1756116c1ff8f56855f078c14f843322161b1c212894f22c50a7e7058bc107fe416c080912d207212320f4c63103c605f47058bc11c9a0ffc1ee905b0e8a048c3b48de9086e193c2868e5682fb05f45d58bc91f720ffc923417da09e05f470941e3962629d48278af682fb04941034115a2363ee2083c01308f21142082c5090f15026e32480130aba026c8ee8edf08ed026e0f18105013619242ae8107022a0fcc1b34115820e078c082809b0c92193432b8115006e00ec00f855d0aca153c0f48579084205f41958380820f078c0828107013619243268657022a15742b285a30b3a153c17182af006e00ec14f80370076007c0df83812626416c8ae8291057e0e149988c24870b007c728804508da4c7c7f5438194ea2ecc728846d06cf3b7c252432ba0b6457444e88a70d02228a0becbab1c26380c6ee8af71c3a05f46fc42af8136192400882ae85c7026c324801103d20abe1fa847923b907a608281070c92193432b8037007615742b281e9053f2eac6ee81231dbe0aba0f4c037020a041c324803b053e11848ee41e3820a041c04d86490c9a195c08a81e9006e00ec00f80130aba15942d1859d0a9e3ae4185902523ba3b7c253810108ee11b423c82af05c627244a78421065630945d98b011c5e39cc0218c912646078a195c3fb14ea2c9458d8b230d4e198c46c80b313750b8e14f82bf1ca2416c5d942bf94ea2bc40e0824915d10abe5d58c1d1c262bdc70e8df900960abc8708cdb01aa1444835429f941e30945d98b011c5e39cc0218c9106b6078e8708ce0820b147426a84d7020e193432b81e9006e00ec2d181e30bc60a7c195852b1dce04143fe429f9bde31ec60b8b9f1ce62bc20f1c01303c50a3626b8f5883c7135c32b8f58820f19242ae8edf0852108c21686490c9a195c08341df9bea09246ea41078aca00dc4a7803b003e004c2a791dd08a211b40f181071bea077c70e41e3976629d47288baa820f253c0838e131bf2380c6ee8af702fb14340918f0c820f0f743a2876920b6040499b932d09b9026e01b856502921924009817d0aca00dc2ae81e304ea041c009854f00760fdc324801f23ba3b7c812847708a20404236847901360a3482d8df8851b09d4776902b181d026e53a8b3b17662f2402191090eaa1b0c36d930501362d740ad90e11699078e2b281070b3a168c0f182bf0076195c6d4854f07ee0a345bc429193be278434089d2851b352c0efc12320b505262118eee820f0a5c009854f0b3a168c2b2803b006e0a341fb864d0cae045400881df05ba041c1e592b5070a0a44295902502020522146c649092e4774245845083bf195c2d182970a9e16742b2803b006e0fdc32681150022041c1e583c705be0a44295828d204a04040cf8149813e05245c3824910c505266fa8b9f03be416c0548c14820f195c2d1859d00761924326811503c6004c0838df5029205f626a848708a247720a4c14902fa0a7c5208a390d0229120bec9df138a1a344e9414986ce2672083c1071b420e744e2411582920fdc0f480370aca168c2a78115052205f2157cc1d1c2639cc6434291884e108420b417d8c5200ec0098ecf21da4024327864d0d2603fc0a3832b1bba2e7c326864f0c5200ec00990ed201203fc106905a829318a40f4803b0026168c0a4817d0c9e1934349829121da402407f814706563572148c421006e15942ce88a1084e) (ReplayFast.packedGroup 6 0x1a5c380d07b1a091a5e1d18d9c895700c430784aa83b70fe4025869720b20dd435d81db23810e8e0a483a30e021bf4391912f15b51c8e6cf860f1aa91c061d18cc11a0a19b439187010e5647dc05b8c628e570ff402590590d7e1da497b8d708e470ff46cf844d1aa90e8e1d18d9c8e430874905439f8cc237541cf8da88e2705e44be466b8cfe23522eec04511350e8e68286d107461c042ee866b0df91a5658d8fa11c2519ae66083fd008a19ac380864d0d2a36cc232906c8e03193413085cb0b5517760198cc10bba19ae2878d948bbb0fe429490ff0ece1dbc3a1870507b6177422991ab1aba318c6aa92e11b290e8e6608433074644bc335843307fa01146f590590d7e1da497b8c3c8cd737ac54643a38da2330433583a30df91bfe5748fa11b651bf66b586f99f422b6a377cb231f42386a1d1c6d119821bbc1fc8cc121fe1d9c3a185dd0796368421983a31b520e7c37c43a387461be62ec88988cd719ac377c5190a1e366a335c3fd008a19ac34a8dd48cd70ff4022866b25ed19b633692a48ddb2a347d08c1c8da310b46024695a1b24b0a2eec65704d246b400f901a887f009c33841518bba3e120a4c14902a22e1a1a8c2f9059d05466608d8d1b3a1a540a883510dda355421f8e9d1aba090436846ed80964b7c375d3010dd3367c35cc42b1b290d4666086b918c505466ce8cc11b1a05441a886e71f2a35740998f548dcf30140a18d5486a30f4c6028c6325b60d4234acd9d1b1a330468286951ad51b4631f8515240a1d9c7a48f031f191ae628a930b1a62369c84592dc8d47097409987da8cd341ec6b34151998234146c6866902a22b6a334cd050cd22b6a34ad3350d2919a666084430cd21d9c78187431b3a42646b586b705ea1a8c6ae46b79b3e10bc60246a39c623552350c3d7266a0f3c20b889e843f18fc01e929107ca114c2a78f7b0d65061609983be82a3110c3b28e791cfa1d34938820107fa44243b486bf0ece3d24863815102a6012c9848515004a453482e821f030a39ba17ac25105e91a7e31f8f468bbb0ff40259309004a01ec3b287691cf21d3435f8e7d23fa47349389109229a080410f87290f5e1dfc23885dd088e3abc2ba469b81aa4c9234cc7d704f641ca34bcef50312019a035c04b08721d9487a8e7900d612ca342d1c107ba15ec0ed86ba8293052417486851b191a561fc910f00664a22349c3fd008a19ac22146859982341456d85150d0919b602283f90cd71da435f90588cc30e6c5df41498cc219b45c38cc10cd641dc6b58f9f08a60524215811b0d231dac6ca41499b9237a4217842b023230ac726850f02911a1e2158b1a8cd73304682842f1b1a19ac5748c0f07fa011498486668cd719ac660466d8cc23304336868717a22e5c5e08bab25be00e42098b3b240a0f8c896876708a63d2473b842d17911a1e6608d8d1aaa14546cf92df08761d9c7a48d6b1f3e114c602842d023639dc6ca466d9a0a363428a866d15d21a16012867181aa467a336cd050cd72b6c334c443218a15ea333c42b1b9919962178a8c8cc3330489f8d8c8c8b01f48594643a5de1c9a29ec10d188112c6164863f10460a1440743ef8a264a7a13fc57f009601ec1e984390c3243d41e687670eca09fc2228e790e9a12c4259853d07dd07d62bf8079098e46dc79c81f50d8919062098f768c5f195c3178241258d18be1818767254918a68dd905a855b479c156462787f20312311d149203111a616484131f3e11a443d4619919e10e230bc27b21e9185628684011e7e10ea266c45b0999184e125863f06c1133e21c87670eca3d2478184d1099e076c2cd460f8fae181e86592a48c0b01943858fd688d311a416b45fd84ba24121d4c3a916b1071601287670eca1da43a186bf07ba0f6c03081c50d5d0d5e08683568bf713b488442f380f600941fe83d30ece1d9473c874d1cfa12cc938910923e609f42d8827f0186087c393924b05e517d603d8025008a0ff41e987670eca1da473c874d0d7e39f4259927122120184100837b0186087c39287290df61ebc2ba85430e4e44ec25a816085e71c9425a92be85a31944168406ba17a08041fe91f325760bcc035453d8186058437d86fd08e112ae1fe928d1eae4a9485e91f30a7a17fc3b481fd0d7e1c4c17984aa8be74a343d28f568be3116c7ab455787fa4a949468f57217a1d943b485ff0a7a1d3435f8557221212ac3ce80c11d7517be0948f7c85f7184417d82d48bcb19343d882412619174e7d08c1a8ad315a47d945c388a6475a2e0c4e502aa26d2067c57f019d16d686593208b2710946814365822e0d922c8d0bb02e90cc6446881f066221fa1c6c38d08561cea175c2eb250915ee1fe8e868af3042c05181c285970cfc165455387761ab21d5c2510755153609f90ce870b047c1c245259f36336a1a2ce3719e230e472d923d1c8d063e1a2818e80d3009c0344521804e3d5a165c5fd05961adc32044ff82663eda275c27b09bf00b482344d79bce0fe46f144d58eee3a8c968435f849633c20d0c35f0342489435644c3805a41e225bcd4f04f62ffa255c0272335129609e852481cf09a4073448b82862bc2233c02908cd0c1e300830688231044309445987f2116204bc021012d121e01087bc88fb15fc2a944798052325223bd2a71d39119e12a932688a312dc724444b804a))))) (q (q (q (ReplayFast.packedGroup 6 0x369c2c5829708661aca060c061198207fc06081930372484c16c8df1073607fc9098df1008a330406a889b02321b04381819d0a1e329472d80b7085a30e20c9c1ff0372484c0df80c100c233047538df1058e064c6448be10956076c21f42c783723a9c14b8344832733040c98c06818306e40608ea7194903060ff80c103720b647d08b2083730fac03087308183018439b82970866030475382c6818330140308cc10096369c36986f10c5a1d1a030c1ff1d5206e40ff8f8b018211a4030822380763d12030c04508721da435f858b052e10cc3ac806d004e16040308617044503060dc84690e560302234c1b90b1607fc7c5868715a106e60dc8c6286eb028c5678ad9021a188a0dcc1ff1d5207fc09d81b9062341546ce41b9852e10cc0dc82c7037201f40ff8f8b1ada00c43438d07043a0c441a38c06862301141e981c506ea301a0dcc1ff02763e2c21983eb21860a5c20b8d050472204c422810d043a2bc2060c023008a028c03e83d31f0a1d9c3b28769217a003c3a686bf2212017c06081b883ff043c6c641b98a8a07fc03e83d303721ac43bd87af0aea15fc22292ad097611c2087c07f07d6074c2c1810f0622318c30c8e99007a47a46ae8d051d3200f48f484688c33367474c8d0507a6186435b8adb07a618640c185f508710c46087900f0b05043e0878d5518c63a9c18847559d3a104c9a181dd1d3d0c3e09c830e86230f4c1888c051b3a10bc30c8d9e8c0b1454660410f821e35522c0cbd90e5629f2087c10f18c50dee3958a84821f1d5403f83eb03a60dec6b5810f02e63012087cd05007a043c051817b011a090456d8d5d043a15ec16486050d79133e093863f1eea106426743678b020d9a3acca9b0e5631223aacc63241a012c3a3c6170dd10c466ce810f241a12d4025861707a60c42396c72f1a09162673c874d1cfa44e413b85430aea1ea42c4458386f635aa188c43921ea1d9c3b2827704f23d2437886450e9a3fa47ce85830b0244e489185750f4e1eb4396877d06223b4c88f46fb82f6498234fc72b1a090dee39e8d8c84031a7c6154161896639f489c912306f608040618161133e1bea311c04b0c451cf601885f08c0f181c8c1473787d61cc603f81488d0f0f5c14b84330d662a54025860f15be4a943b28e7920321a1a1bac37521fd1cbe3428d9f089a2b6a342c5af15b617d421590ef1b290dd601383750d091c062fa90ee8dd73044547857b17e91b9e542907b15011ace541806d15a11a7e0a18ad68d2714147cc46698cd234022eec027217a47cc10e869e84cf0a644f441d38292099c5c38cc103a6012c2d786ea84c7050c60241d3998236340e985dd07fa098c56d45dd8bba098e1318f950dcd098e6ae826323dd177679187690d7e177456d467199862a522abc06d1809110e6ac806d17f1074e66086710886074c6ce4443998219c47538730868b10cc163c06d1c31099e0a4869304ce2e1c66083450886012c6c68515233210ec3b38f491e06318c7f682c71ab911d66618ae888870f4c61d8c2b25b614549028bdf0ece3fb47a48f03182e0b1e23a82c70d650d166028d8d0e024b7c74c913f1b65099e0a48693170e33041a2867103a6398c61c92df1d3237420e9d0550aca3ddc806810107ee114c0e9863104cd0d1621984431d4e38641fc83448887330422185570e5e1cc689f8e188e5f3304380872f225e44fc60e92df1b651cbe660913f15ed1c0689f8e1a8aaf110c6158e531caa2c4c705912f0c1e3722221ccc1008a110c27281bf0aae382a349c149085a2e1c1e98cc11b1a145437f8e990d261cbc2bf92db08761d9c398913b0b1610cc38047319d3237347ca8def04c63fb48f78aa08e5f33046c686ff1d32374c7ca8723a40637ca380c5d50ff1110e22187690d7e226a37fcea71b391b7e01392b08d3f009c1fe91f303fa17ca338cea71ca511d631f84750d3d19b67538e1887d31cac5cb434b97563e8453a414982922e1a0a8c5190a1e2f320a4c14902a20976660834b0b161c0412e804b085619b409a86df007a11941f48f4b030a138c2b586708dbf10cc70993091eaa253a336c04b19824c4425986d50d7e19b492783f726121f3434a466d8096384c984866587fa1bf212eccc106961c04682842b0cda162c1fe872b1ad600f423283e90ad61994482825d0bba373435f8e688ccb162c6ae8665026a46ac27186718a523e02332c0250cca143c3384665808a327c44d86df08950d2e660834b0cca1bfc682802f1ada3e84927846516420fdc05b80d5194a4c948d5851d1cb51bfe68286fd08560ff4012869b1c26119405b8c9f026a46fa377c42b1cb5199602583f926121ae21a5c34b0cca19b621786ec8ccb0d2c660842b085e307461983bf029e04d45ef434b998210cc336834b0cca1bbc61c4665a25e1992377d0af15b90d2e1fc8d0508660d2c34bc06d18710d2e019842b0cca00d48d6842f1866303c60b925304860e6c16481190ece1bc439987430c5a0d2c1ed8bdf0c62114c96b4557804e155a035c60f07f24b8c013806a82a31a5c0a4872319821bbc68281510df91bbe6608cc30dde1bb42198deb0dfd1bbe66086ef1a0a091c397803d249e11941f483f7056b153c15a472f9982330c14b858b15a247bc9748f548ddf1bbc682802501aa467c2878f3718751cae01292ae8e47) (q (ReplayFast.packedGroup 6 0x1aa007c04b08721d9473c80950e9a448c06191390ed21afc3b390f504ee09e41e9872b001d01ae0018061026a012c21c87651cf202540a580f90026024407d83eb00fe052429584e106a609b2017c00324020182007c07b0046417400780d70a8a1f82001cd8d000601fc1f5802f1fde0304035802f0006096401d807f07d60fdc00a91e903a50306087812d03a500be0178003018206e41fc866c837301fc1f581d3021e429c03540c180fe0fac0e9802f068a000c03591e5005e043c29f812d0fb6090439e8bfb1a9603046ac406b80d600bc001807f07d6074c7f7812d06ce0182035c07f07d6074c035802f000606e41fe83f91d4e2be20dcc1b900d600bc0018433021e14fc09690550d2e307a0dcc02f06ce000c087812d20aa060c035802f1aae03ac025861703f635b2035c07f07d6074c035802f06cd01ae017810f0a7e01ac21c87670e8640445fd406b8a7e012c87a806b0e7a02a2035c04b21ea03ac0c185af00d606e4877816108561d048088db083731d9c3a190111a9501ae025807b07a609e413b84390ece1d943b487431cf21d3435f9011012a44e48918ad10186008c0b0914d03720f32017c07f07d600bc0e98755000500be0018e99005e000c13f83f707fa3ddc590402f80fe0fac001802f0eaa074a017c07f07d6074c0018e9900060c3c13f83f707fa3a7c5788ae90a9e092c17a84b5095e2a8c58d853f08562a349558b228007363403f83eb00d6074c1fc83fd07ee00bc001839715ee44bc70c4397872e47a401a8366872f0fe41fb8367028634146ee8397025a307464380d1241a384a1cbc1270961000e03e8e9d201e3a7c948817b077e09042a7845302020e5c56e80031a090e5e0bd860d05ae403c682856f1f8a35721bdcee318390d9e21983eb129d00be035802f068b0fe46b542d99dc63012017c34500fe0fac03581d305b23a7412083f725223a7c3068f5502720b5c08090a708a6153c68280030b3e3574164887e800700bc6f88ca50592028c9a180bb042a1b943878002868b01fc1f581d305b23d5409c87171d390c461d5824b157d0bd6093861285b301ac1fe8ada84ff018403f83eb03a614fc602827f00d6018403f83eb03a604b4188427f80c201fc1f581d3025a49dc120806b061e35540608d5c80d701ac030807f07d6074c29f8c2b05ea0b6413f806b00c201fc1f581d30a7e04b48288c1d20f630e217ac27f00d6018403f83eb03a614fc39e8bee85b3018403f83eb03a6429c682806100fe0fac0e9853f04fe01ac6078c1d151a40447d6857a850741ec1bd427f80c201fc1f581d300fb04b41df406b80fe0fac0e98061025a01f4828806b1b1e018409683bf20a235b468280330be101ae0358061025a0efc334406b850601f40358d0525c6018409683bf04fe10e43b38f0305ea2b443518d5884ff01840ffc12d077e386a035c061025a0efc0c180eb05b209fc03581fe84ff018409683bf030609fc0c185f521d610dc8778e1f0a0a434c70a42d985b201ac0fd42d984fe34a2141cd050b5e060c03080eb03fe018409683bf1ad507fe84c8741263a05820fdd0111f2205843a041b984420d9a055c0ab0505030621c87671e06012c30b84ce80fb01f406081b91aa9058673c874d02c106e60c1804b0c2e0164682872f1ca9030603080c1214e2ba2060c07d009601848538617164501f603e80c10b5e060c2158d8d1a0a1c046e640c180c2429c0c1872d1b1901f603090a71a0a060c3428ad680c3030403e806103fe1cdc7548d0525c6321a0c9cea90e61030674c81fa80fb07ec74c81fb00c207fc03f83eb0292435c652406180c206e403e406180c201f40c980c10b1607fc21984751f420b6217cc1830e6d030603e8da71cf21d9421c407d832607fc6608f8b027607ec8958ea91fde023c12080c105f210fc03e834505522fea1a2c58b08660fac350407d80fa0f4c25c92d91ade0f4c03e84b925b234241a28397021a358221fc4331d520fac2178bfb02763fbc7c583758b161a8217cc13b1fde44ac7c58a8309162aec167c10d0592203c8ff82cf05f214ac0db40c183f633040ff813b011e09047a2801f1fde3aa48958f8b03260dd4060843f0a3e1e4c78a8f9908a618c43a191571cda35ba21fc43f1ad201ac83d8d40818307fc1f58cc11f1607ec8958ea9027610fc219842b1bde0434060437583fe33047c581fb22563aa47a2801f06ea1e4c2298f5715a110fe05184e50c4604346ac860706e90d1602280a300fa0f4c84c81c50e8210dc73a874d0bf641ba16ccbf7058f01b46a54193832607ec0dcc3eb030601fc74c8148832707fc6608ea9198207fc0c981b903f701846aa41b9a256435c6f84193998204340ff813b1f1610cc1f580c1882e204a030c061018207fc7d08d3f198103060308cc1198607fc0dc9213018210e43b28e7900c2064c1638c57037210cc0fd92c518b107ee62c80c108721db438e806119823db48e481fb0ece1d0c018915708ba115c5ef84390ece1d0c1ee824b0eca1d34781860f227211f43198924858f07fc03080c108721d9473c81b91982369c16392130b160a5c2198442858f030421c87651cf201846608da70ece1bc431681ff1e0606e40c9874308660b1c962842d0d290b1e1258c1d22ae114c60190810c623ef40edc42b1811064e66086711982) (ReplayFast.packedGroup 6 0xc06b822f03e607ee9a18cc083e7035c0e1814300be30e4025835b0ddd074e02f80d70286070c7fb8e188387000c32081b90386386c313805e8387000c02f87f7022e33020dcc05f1f0e35aa06bc0d71b3a190400140eb824a4ce206bcd6b01d6035c6aa40eb838610cc0dc80eb181e10bc6e940eb80be03ac0f992c70492074a0f9c05f1be6092496341d3885e2fe20e1cd6b0d6e017c1fc80d70892372206bc05f005a000c0df80d683731a5c70c40a7807e095c09b858d01f203ec2af801b014e0c640f941939eee1244806418f8a0e132a0b4c0132311058629b8fa282b3412c6a540ef81de12ca07bc4550c8503163468a068007017c07b800315920312001c0f7198203140ac80f707f2000c0e086dd02c236347d8842d02d236520b0c00301ee0fe40b081c082d3141c22c41618202011401683f919ce042c87f81650a0a06bc0698fea82b31b1c3b38362818b000c07b83f9018a2b6a07bc0f71a0905260098f58821304f425f40f7805603dc6b58109015a3632084ccc1000636340a4815915b60ff4084843882b305643688d9482b30eb46c6414988260344089c3ad1b29043e12f912682130bcc2fa40f781ee330408483730df9042607b800319822f142198deb0dd903de07b8d6b021214ac23290c9064504260158665216903de3328159005642d2001c0031aa903ae1fc862e801f14ac44e40038006003c5c340d787f24a943b28e790e9a39f489c82770be5003e00783f9005a42d41228d04801f35540078d6a818302a4742400f80be34141bb800f0df2091401590b507ee412c3628e790fae0ddc56d80d70182330206bd21b1b19030601c82d8801f003c6cf40bda4b6042a056c515023e4a7a055c57f049a01e402587d704f64aac36986d923f2426c3638f03088a1c7421d80851f7a189415192170cfa17e40c7400f9ad6017c0078d05015603046aa40ab9aaa02ac01c8413085e30ac1f18453213e10ac61940ab815a3412007cd05001e02ac05e8db301830ddc37e40bd81563414007804b1f4202f457483fd0cce3e8457493091982496c7398c70817b3e84056c37715b502ae682800f00060fac0a4834b172e2eac2bd925b0d7610ac5a68e7923062f22007c00f1b1902862868ebe801f003c6aa4095825234ba007c00f0d710246122802b00d7144c75f400f80be003c2838d050056091478783f71ad600e41f18453213d01861dd826a80bf000c5c3402f8a2610ec3b380bd0626153c2e1400f95b6003c01781011f1100be00785af005e37241bb8d04805f00841fe804b221a3304017806121de10dc28285131f32375436391110102058409486bb1b52017c1dd91ae80c344341fe87670eca1da42fa86c71cf21afc89b402f80420ff48f88f85216a1d9414c8980801f0ff42d7800307d605240c1800f16ce2e4c2fa90ef08562e52007c00f00062f041f58149030616bc68283fd00960f4c8a78025043a17d435e86bb22c243bc73c874d02c23a148dc910902ae191413b85430b1215d42ed91310f59003e0078adb02023e24035400f8b16000c1f5800f005e33040e9806115ce2af408f825304de202a030c24d24362b5a017c58b0006012c017806115ce2af408482530056417c1f7880b02963754139853722e10186001804b00f60f4c1268d0521e200ac36686c50d92131c38e8e790dc21414259814b036606bc1ca80d3054e01840488579153d024687886cd0e3a09341ca82a70d921b84362802b0b160364085880b038609cc05183bb154d01860018d0521e200ac26385050d8a39e4259814b036606bc069804b00f60f4c56b90f10d9a1c741268395054e1b2437086c50b16049440581c304e60d3c05080f6805f000c535400f87d60ff4007818303a6437c38a802125fa094c688400f87fa3304007806b00424bf401783fd1a223114030811280d7000c34f8b96801f03ac66083fd0046003c97e806b005f094c01790f080d7344488580618d8e025a007c5af00060fa401183fd00062d9c5b88f85001e4aec3b280ad01560582017cf0f0d8e1a4a001c02f1d3201fc1f58061000601fc1f5813b029101860a4802f00063d54035843307d644ac882806107fa2b041fc871f059e2a6a035c02f000600f40358259242234dc030406b80060fac0c9402f805e0d1401783f7249e000a017c00300c204d40178cc1268a0be2017c06b005e018429f8c0e805f000c03081630006018409a93450182018403f83eb005e0524001843307d614fc0488430805f00bc030807f07d6025429f81488183000c0308135268a000c03083eb018214fc12e40c180d6301204ac06b0006018409a807f07d6025422984dd0a56052204ac095183e1bac0189000812b0a0c373852117dd024609a90430a3e3c543c9929702d2192407d838d11ca140c24281b080d735540018061026a01ac82a858b00fe02540488f8b07450246048809500d6000c030813520aa162c060860f0bba2b7a060cd6f19f61134568409580d602440018061026a41541f5807f02923e2c21585af0b1602546b485dd15b10256025800300c204d482a83eb00fe05248218f8b085616bc2c580c10a1a10f43b28e790e9a02547429139029609d42b880f901f63cac39d85bf0b423c22060cd710bba2b82048c00300c204d4035905507d601fc7d5814880d7000c0308135268a))) (q (q (ReplayFast.packedGroup 6 0x602144c88d11a60ccc43f404585a2006476880f504b6169c2b183050089015611780551f950116022826683d7000c71d404584b6169c2b281eb045e3f3c1fb804483d7133c20b845880333a9c07a857b003207ac14482b18aca1692133c2671c750a26120850303ca099e0018e4a83d709040f381818a060fe4001830e803303d42bd80190b0207942c58e3b0386362200cc5a70ac60b44947861f05be0b74072828905a2169c2b1861f05ba19d416f928f1d7a15942a7858b0b020a4c01b81eb003201cc24e84550302099c1a18da885130a5415e40f59d4e0b442bd80f506363b446d0852101d623ca0cfc19f05120ac218dc3050ac6169207ac49101e90b2e2d2803703ba036a07ac0f50b49083633a866f05ba178430f41e789a63dda0c0c3cd097503d62d582410af6159407a81e508e103d62d581e70ac615942bd81bf05a2162c30f830b05ba19d407a40bf85ba0c2c78b831b036a02fc24e843d059503d6106818101ea03ac40f4181836a124c24e8181059610f419fc899067e21fa158ce1705622f321a4c3491b1114860d484b088ab14840e184548b03169c2b2894f082e22822bdc2650b5515e629585759182234434088d48abf0ffc36f455da0522c8a227c013089d06f62ae81bc898b01ec26243c58b160f1200ac0370029082603d820887430e8466d454585fe2402106c20d028e207a265c53f0a05011602284ca88eb141c71743cd856e0e7423a8a430e7619f452242678a8a099c1e6454593ae270433f89d484cf264c133453f8a7e356a23ac39d08e914fe6a6824916fd14867168bb7209e37f2227c44f0191140e71d8bb31c5238bc6fc8d471bc5134e24b900c8597229443d88a7112a188433f82ca899f0fdc7bb894e88b3116445240c9819211fa265cbb3038237e20c0c881100a02cc45840e1830206d206dc053081a3aca02ac0db00aa478c07044bf9d7a3b540f6446988d2392a25dc4bb0a12144c6e044bb9b8e14346df42f7909a218c14c887081d303a428782f6896312c446044b591a2235433d88d28963235433e88d2895731846c581e91ad1124601b8fae865b2264446832d11a5122e44c866b11a50fbe1f78898890b11146f343ef91a21a0c46a41e591a62344344889881eb03d405f843d03c90cbe19783ee88eb287c5038333148507966ee8de908922e7a075c1e501d6049c5e0443d887a379a062ca11018a282a238cdf508e238745e992651cad11c618784699c3a0ffc59241df83be2e3222ec02d25811166451867b114d0cee709850d1c390cbe19d832f230d0cee43b833b1105115e1978a1e86530cec19489fe861f2eec1878e02864f41045098327146502fe43c80bf065a0cfc43b4455977a390c8278e06888b048c0938bb8887b10f4578444394ba296c3418a3886932f4c5928e711c390d0e2218343141a0cec51d434386920d0c5014443936e275419f89c0887f143c559443d87fe37721f4c3e918b910be79591248837046c18943fd81aa010c84943f9808a378a1e6c3cd13350fbe4298855064e215a1f4cbff0f9e36021e6c9a50cfe269a1d5c39d0a1a3d021d1c59f02f90e5e2878cc0872b0ffc224438d824e34ba1bdc3ff07a2010c03d81c521dd0dde08c892086e7055476243678a32143c71a43639b6e0b8c635426b88b609ac827434f80664ac21a5c03509fd0d1667e8d5b0486353218cd33d05710c4e7dc878709990c3e71f8e4b1a8e391217cc4af22810bd61d68d2485e732a43e78e5e85b304a494f42d1884e0ae2167cd491a1e092468c42b9808a35da154c2451d7d072601c84130391037606e827e853f1424141c4af222909fe0988fe484db0fdc7e7426ba3aa134a0ccc5110331098e16b86110ca6138a12ec26922b5095e0aa841a83f736048248c5c83eb00a498c41f3805240f205ec13920a102ae9798da880bf017c6f340a79d4e2e1a02fc39f19d63322022cd83000702ac001804500be0ff48118cc1014e02f47c440ab9b1a017c055800283b714a4168419183222b32053c0a71ad5074e1248d58814f029c001419184922b3a055c1251f12017a001c00315b5029e02f83f919ce10e2001c1db000602ac11781fb014e045c02f40a783b6029c00181910155029e66080a703b6070c2c5805f137a02143638767240a074a053ccc103b607cc00180ab009608bc02f80291e52417c83086c70296318c3b380a7240a36320f9c2630155076e02f81c301563ec46b540ab80be02ac0f9812503a73e846c640ab9aaa074c0f98fa11b1a070c02f80ab075a1ba20e9c1f30386017c0e983f704ae3e8402f802903860934001913d18560eb40fa81db1865095e12680850d8e1d9c21d8cc10a2a4a847d0918b185507ce6b581c300be0fe401692fd1aa9074e12682b88393118c1f141c3802e36720dcc1251859035e70581291bb9005e06b800303a6070c7d383eb000616bc0a1822f006e017c21981b9022e042c6608ffd002e45b421841c383a6070c02f802900063ddc1fb856501ae16bc21990b5048240d20e1c1d300be070c0918117021633040e48ddd0a5638920e4c05f022e33041fc81c92549070e02f802900be020436387670d8a39e406b81c3000600dc6d987d7087230741fb837b19824a8415441d383a60a7c02f41d3800619040dc41c39f0e017a06bc1d301ae070c73141d383a6) (ReplayFast.packedGroup 6 0x4cf456f40af9bda37941bd933d15e5026e8618ddf01521852048cd291a7647643b38f490e8602441c68d1c812309a41ec40719b6a372c6098d1502b2429c3c68c74808b01145e480950cf20064038804505a239746a98c030cf20b4413d8d03048a412c28086cd0e3a100415182b70d16195c14789f0808b01c433c8019012a0b442868091008a026c057850d0a0212f40c1827b0006185421d876d0eca1f0c73c834d1f4a3a2c8228543009215dc3d386f702562e7c09e828f122d026e16880950cf20064038809101362ccc331850d0cf210ec3b2875b08162d042958a5d1d9e4a1a04dc04505a2025433c801900e20244331850d005619e404d404585a2025433c801900e20244331850d030602fc0628b2f008a09ec21d80030eda1d945b687c30eb605a2062cbeb0a1a10ec3b2875b1cf21db43e187670d8e000c331867905a2011413d8e8b0fca0004120915b0b520f1c167854f050e0fdc94640bf8122198c28686791a1a2d9c016809b817e3afa048cd090a1a374c2808bd080e319e400c809500e2340c6a98b850122362a038c50d012a01c404d8bf7015f1404598409b80e2026c01980950cf2006405786630a1a031413d82a9000610ec3b3876d0eca3d243a1871d0f8639e43ad834d1f4a428474585430832057c0ae804909f215dc3d687af0efa2e0c0b8c0031dca063c1ef86310a9e1ca42d38241242d0316038809b0066025433c8019015e198c28682d116f24a7c75f81010482352417888d480e319e400c8beb012a19e400c809b015e1434062843b0eca39e4745800116ca143475f80710a1a476a0b4c40d050d031668882f916cd011646088d50cea40247688ecf072245d41b7823511320cb44388837109a011417783a504fa05742a540af85a2031405741599b960dec57540c585a22f44019850d05520be46e540bd80f6143406240af8a1a2dd48ed8d3a813703d433c801908761d9c3638cfb012a05645be4095812a435c82882610202026c6b28d811afe12bc28483e68137025433c82d104c20bf4828812d225e02f486b80191a0a02bc04d8def15b20ffc255409b8cf20b4413082fd20a2040489790d70032143404d866314ba06a407dc2c5058203961028b1f0475026e286912f01ca2a4404d8c2e81cb098489780dd162e12bc1f340dd80f603161e883ff0086071421b40af9ad24a4c6b7409b87fe0a7a04ac09b1776026c16880950cf2006433c80af179214340628bd08137026c722809b185219e400c809501360b4484180dd01c2198c0578de7049e07ec09882c90246098c49140e185a2392206ec6790032341205fc24105fa150204dc2d1012a19e400c80bf1b2a00b4841850d1a0a026c6f9824f1d7d03163318540817f35a404d8e1a815f19bc76791a68137198c05f4095812a19e400c809b1bce19e405740bf818a235204ac2d1012a03145e4929317a1025633c801905a2026c06280951bde02fc0168d8b0a260b6205fc0f51c12349409280be812b4a4c04a8e550a1a0be2062c6791da219bc76783910bc2079476a82c2812b383c6948ddf02e23a4c04a409b8cf2026a05fc02b253d02be1878d05049e2eea04dc2d101363b3c1db83ef076e097c04d82d10301026e168809b03ca3b4425a409b85a2083424583050c06169202dc45b1c81015661b8507186100667538019006e0b447d784308033006402d805505a20a3c767809b0b4636841688ecf01f6195c1f78ed91d723af40b482e105ba0c2c295827f01c1026e32b809b03be218a04dc6530cae026c25f83ef1d9a08f40f6409b8cae037407d83ef1db23af417b832f1b51016e02a82d100323b3c02d826501363ddc0f381930aea1014133409b851e3b3c05f809b060e02ba04dc3ef0c023b6432d80450c5615146d4405b84e2015416880191d9e016c2a7809b017e0fbc057cecd015d02fe1478dd5017e392a04dc601097d016e1478ecf057e016c1838ecd013602be2ba81a9035621fc40f80af1005016e147805b013702fc6ea405b851e3b3c1f78ed91d7221c442682f701ca02a44018031251a016c574405584b6026c7d3805500320314183809b05a23b3c2bc40fb860e15e2076c0311ead031600c809b04b616a406e82d104b6060407682bd045a031206ec6570c9203742f140ed85a2096c0c0865707122c7c062c65705a23b3c295829108860adc76580c50652115a04dd0bf01da096c02ac01901f601542c7834880ab096c04d834907620ef402a40fb84b6477c1a440ed8032067c12d82d1076e0c1c97f8ecf0aea06a40d280fb10c6235440f8837111a0cd419e80ed0cc631f20cfc2d100323b3c12d83ef03033b646858eb881eb144c2868e08817f02fc438827b181502fe5eb8e591c3e0e545944045909a226414e887080330064022813b20a90116158801905a2011476880f5017e099a07ac04505a23b4400c8491017e11a42d282d11da2153c450852b01ea138422984810202067a07ac4db0352138a05fc52b096101160228267008a12440df82d108d216ac1208bd31cce30f459284871e8501160f282d108620b4410680190af616ac16585a51d7a06fc2c585630c3e14ac94380be80333a9c16880191da203d42bd8181008a064c2ba8266808b15ec07a8019008a060426582d11da2000c1338de70a4211144794181860a079c2b185a70482)) (q (ReplayFast.packedGroup 6 0x64c06ecd83035200fc01e908501b9071612b8179106d06163e584f52141037606e803f1b06365421481c5077e04042028e9f25221834229876b030a0b5c0ed4185830a05e441b825717ce2a240a78bdc83b708e498d89951a0a0b246f441c581ba360c6ca82391b1a071428389a30a6e36820e2d02915b5037601f803d1b2a480c84283bf020210146c68d5d095e184a01fcd8301ba00fc0c7419f82361daa01fc193007d03766c180dd1b2a33040c3c50f038903766ca8d83007e061c06e818f80062dfa0c3c0dd08520164071818f08761d9473c819f04961e845c68b31077614dc51c88df0536061c04c419f807210ec3b6871d01b608541508429166209ec2138b8a831f3e840ee40dd838a404c7d080030a0e35ca01fcd831b2a00fc06e8bd300062dfc3fc819f14d2143c95088c10eca14a4538818f084e29e20cfc19f03b314a4460850f16b9067e0cf843b0eca39e45ae8f2d08522cea0cfc50f075103766c1803f0006365406e819f19822c141b38021098d067e6ca8d83007e0374126819f1572143c90d84c71632007c842419f80420446263850f19e90376126800301ba3304287921b098e2304010852915fd03761268863022209cc06e819f02fa14a40ed854f11820404213850f02da2ada0cfc19f0a022aa490d8ac481bb09343fa80210d9a131c3dc85070a1e33b4232817d22ce153c213907f01b904462028f7f0222067c0e2c029098d067e283843e822310147bf8021098e141c2878cec807f044401f81c514f62ddc10e819e838b360c08880031c7600fc0888d831b2a2b8412687f500421b3426387b90a0e08e48148e57132211940be82731f1e4cba01fc11117a6360c0888d95000600fc582802125fa131c1fb85071efe38b201fc03f210a071458891db1631071601f90850042131c2838e56822336546c18111038a11948b4827316d2218a0e2c537038a08e40ec89a303bb141c5e041d9a05229d20e2c239075a4c6c4264111822206a20d5c1270ed506a60018d76822310a401f90850a6e23042838c2b007e421429b88c10a0e04440d487f90ff62c4c5e080eb008609347a1802920be1b142749145084e39520d4c4050a6e0eec09791190366059c21383e30936402a088cbc124ce326a00ec11100390696298813d077606648179168833f08e44264129825247842f741998a6219442a94193a4b249d4213840681e7104c74f8f9f1d3a0efc01e804d1eca405c0ee8e832266080c0799346831f15fc3fd924a830309345c0401b8036113a0b8c247049a2dba0b7d335252905a69768cee82bb09342bf827b075e08cc74587cb0fae428490b85b903fa4744023837f200d056614789ee825709bc43140e18db60822059d275080e4962022c0450cc6143433c82d101663b3c46a40b385a2230433c80b311aa3b440f240b3841a3af42508493142a238c0598a5281bb33cc591814f194d030601380c0818b00b42c840c187fe4a3205fc11f226a3a4c13540bd88da15c41fa40af82aa3cb48348198813715f421d4091822e4a7a038c11f21ce081a000c0711c8a01c40008003085235d2038cd830136000433c82d101223b3c0388429015e000c56940af804e0ffc658928c8137000421480958006358a048d293008901c633a839102de0762022c2d11b3d00ce1ff8f1080330b4470d4001800236040008095003200cc0228663096e19e416890c31bce0e74038839105d62912038c9f31da227aa00cc00117fe0004019804500e200645c0827b0cc609148258e9709be1b34362821b042e1c743e18e7905460d342dd90a10732150c2bb815d200d006633c801919fd01c60008d64808b02540008d4e80670384000c0950cf20b4400c8045000201c47c590c31bde00cc6a9839d0122306c5f98a8b04860ffc10e82a71e7e10e2048c091216e2b62048cd2515ea090c1bc40339c2a373c6a08c35163a00cc1ff925480e30004601809105a2025433c8019008a0004038827b051e21c2048c0950002354a038ce151b9e35047278c350a26000c21d8e330ed24cf435f8b1d07fe453a000c0450cf20064286807100023e2c861809101362fe41ce843b0eda1c745f58243054e0874541409ba1863e2c09d850d04f6026c21d876d0eca1c7473c90a1208a052c057839d0c2a0a8c5498241085d02be7c58ace813746747e34091812a2fdc04a86790032011400080911f16143467b80dd1599024604a8d4a800301c402286790032024400090c30cc6143421d876d0ec22fe490e8c008003198c286827b0006430c04d843b0ece1db43b28f490e861c743e187611cf21d6c1a685bb21423f1c74590450a8610640af815d0002012427c80af0c2a15dc3d687af0efa05c457790a718f102be057921d189a429c56240af957e429c623409b84f6198c04d861504f637642b391d918ee1d948538e791f8e2bb204dc50d1a46345c8ec875f2439024604a8bf7012a19e400c804500e233dc28682d1012210ec3b2875b0816037456690a718a902462868daf23b21d9473c875b081631a48538ae300860302038c0450cf2006404a82d100e230241688f8b012234246b7825d0a1a14ac05e8af305920e745058351147102466da8c131a2a02f45754071808a19e400c809505a230ec28680710006024404d843b0eda1c7486180af073a090c153821d1af6) (ReplayFast.packedGroup 6 0xf4c0c240178632007407180171f4200e420981730c820f8c22980471baa2f4c1688e4b000638ec97d82151cce006c6a1909f1a79011e0b982d10862104c071853700720f8c7ae85610ab6072432092fb00a639ac1fa84830bda191c2d580610d59006e2808e9700a9005e6d08017003a011c5cb853700361934252928708520b445e88bc916762d340278b9e8037006c29b82d108522f445e48bc11676141c0ac4047803a005c29b804700e6193480a92870852153c86084530b5609040448db1181a412463440739b66006c0ea8dcc808f007400b801b0a6e011c2528d9500e63632023c01d002e006c29b82d10306016402384bd0c9a405494384290a9e430422985ab048202241f980850d9a1b14363871d1cf21d9c043843b013e174c642851b04f63a2c85081570f2e0a8c90b804906e21c9204fc0850d8a39d43769037190d021e6108e152092322a023c01d002e006c29b8429002e011c7098e0b00e7141c4604047881a014c07182d1005a021c0238def049245ac0758c331c9a1b14364827b23da351422d8e790dc23a1410a800500e602ec01b81ca808f00b41f580eb01024a7c36686c50a0e1c743e18e791bd230ac74590a1049209ec024804702be13bc90b85bd0b760b6c2a187ab0aed021e72e93411ca9006e6a7801b1775013e051810d24c5006e7018537009e193425292871bce10a4085802d0492006c043404f8a6e0b4402783bb0c9e1ab4354861b0c3a402404f8101025e10a4016801b0101013e6f3848508520b447248e3f07d60164124802d010e1b2c74886c51cf20f4403c8e45185211ec257924b0892133422d8e8b2142161420184d1000a13b43ab863d07aa1f2200dc3e90d89005e00b81eb0035005e00d8095003a006c00b864f0a6e0eec356861d0c360b443549009094a027c097804f0b0e000c5d78bb11b2e2d12027c003192238a471784b9267d005e04a804f002e3ba45cb805b8a6e179200bc05b0b1640542a785370c9a4a1c07180170bca0fdc26b8c911c5e092425c808901e2114c18684ad05fe0a22027c04f00b72ecc2c581c2809f162c0e18e2908ea476a00dc01d1c96006c252801b1c06353c6f38bbb0a6e1934943810b049240542a78ec90d4d006e29b80e30036013c1dd864f0d5a1aa430d861d1aca2eec6e180e3009e0b44804809f0202016c07182d1036a05ac87685e908fe11ac25383f703f1016e168805b184607b4710405b8dba1b1473c805b04060904314404f9bce051c0278dad174a380464082491f2e3bc2027c1471bce06bc0a58165009e370a0b2c587177207a45a3404f9bce09243ca401b8a6e038c168801b077604bc327804f0d52186c30e9009013f0da41b5826505a901360d886768037359429b80e305a208140b2804d036a027c1e082071b8612146f38bbb0492117426184530a9e16942d4869d1f8212a400d80fe840f0fdc136913d220108162428de71776370c1248e2300b71b743628e790406117410287d700b5081622d8c26840711443eb8c2883db1b743628e790f9e31b464787d7192d007600e8d548173000c687400b801602e20f2c12f103107660018b9083ab4d046e441c5800636ea094c3ff1f3100fe25785070251007601f801d1ad506960918dd682bb1c743e18e7902b9068e12690b0833346943628a2282cf009c0d1401d803a3672088c0d301e7143c1b940ed8a1e07b200ec01d0aad036e0368a8c818f000c61240b1950e41d45f8401d9b0600740d4842715b642dc6cf401d80da02c461e80b11b0600740798d9500da031c28785291181031e7c58be881633654079806d003a3e2c0b181c4803b360c00e8d9501622e3401681108163360c00e8d9501e60764126802d072e3afa00ec5571b0600740588b8d049a069c57040b181e6069400e8d831b2a03cc7a680b114ea0ffc21c87651cf2460c5a640b18262207c0188a7507fe4aec05880ec803b07946c180f31b2a075400e800317a6093401680830d8a031c08582f2818f04f401b80a5062e08c406d8e3a803b0eec32885310d5245a40cc813d006e038c0fb8ee1090618741c991471f2608c40b380c7040600740c74203849a318c25c890283ab36540ea87a1170e412463141d583ca360c0798037000607547d78e3a83ab00dc00181d5049a092c5ce816701b50756098803703aa218a0fec57f09a907ee2298631116a1dda0b3c2290a6204c405282311e66059c770415984f605620f6c5b5087503ce0798d9c83cf4cf406441d581c614dc6af81af036e0ed47c98fcb03aa031c11840f381e600fc6b540f39b1a360c0798d9523b21d9c3a1911d15b503ce6c18d9501e6079c8ec87671e924b4c66041e7a67a141c46080030a6e38ea0f2c03f02dd077e8e38787202103861e880e11f8d0776081914a83b70f44070932083631ab41c386a4833f000c5d1418581c21f5a079cb8701e6360c6ca802d098e141c6c640f3807e2df46c18d95007e0eb46b340dd830a1312064c0031c6d013e355900b072606c201fcd9d01ba3e840ed80dd007e360c6ca81dd007a104c7cf84631d3e15a422985490192013c0cf8cc0809f00f42098e9f0ad603cc7cf83bf214e038c9a18139202e3f6c17d82030ade013c11b82dd06023c5c18f8f4f1bea19cc1938a4512fe13dc51b41dd8eaa3e7c6608453033f000c0cf8d7283b7)))) (q (q (ReplayFast.packedGroup 6 0x5620a7c04307fe4c240a7803b2422419464f414f80860ffc984802701aa1f3483291a10d7a14143a183db08a646ac6508151189d04a605b8107001a3304295813b07fe009c0a79070818f04d4908801301f23d640a584e10a0a4332034c069084a031a034c00d020e02dc0948cc101aa01a2094d0d702761e4c28f808f1e2a114c120863123821d243a187b9025210ac6048fbd180d04a6013812880b7172c02d416b88660dd20accd0502a30ffc2aa8e8d00ce1d043a28e790ed2177a0a7c02707fe1d143a18769265a04a20a0c5070505041e0068d8d01b30ffc39e40c9a44e0a5205bc00d07fe089a041cf27170d00360068d5480ab09540fa400d95b6056400640458c1215ac32c400d801a01540228095201e032474e8241010a000c92783f71fc20ad471c40458852003402a8045012a02140018c2524023aa46608003016d01160068055008a382c60e80830086109465c93011ad1020e8959105010631641ab8d58808b00f48428d8c801b0564006402f8b964aca006cd6b035210a400681a8803f093c85a400d884a01540068003184a063c0428043005e007c1ad8cc0803f496c0018e731921003602a801f1b1a00342329085080a05f47bf80130022041c06c80451876153c010922304a62fb45f1814117b2171c5f9404582fa153c2028f7f08ca496c022810b17da05b461d40d9829e036472e8043080a42140088465020e004c7bf817d004205440a082570216417a0a8c1511e861b1473c8f2d198903660a784051efe119492d804502a23d0c3628e7501b1054612982551a39053e0be854f080a3dfc2c5857f2172094c12a814f1a06010c98081c6829f10147bf846524b601146238e731bdd00366c68465210a10140be8f7f00260044083854f02a22cf459c8b2f0afe0034596814f23862cac1288141166900362bf84051efe2cbc0be854f08ca496c0228b2b166a094483f87b30f6e4ab4386800d100105465c28151008605aa0a8c46524b601140a88ba106ae2d420a8c17d08ca1014022925b0a9e3dfc0f18b4d20fe3c148c140af88ca42140be852b020e0542022c13d1d81007e022801f1ca602bc2329085080a05f40098011020e2f3c0a081b10a0a13740808192828304dc93680f901fa0e2c0bf80cd0c96151c1fa40af803e394c09e8faa803f363432b8465210a05f42ac9283003e041c0a884e30a0a040494f8b5d169a053c5e44045808a363c5c481af24b6334c0c94045808a3634232908502fa403408381510a0a0602022cb83015e1194842817d201a041c2b082d702a214ac294814109c6178c2ce83310089054623290f3212102be5c181c308ca42140be90e9002605440c2828d09c604045ae8b9f17922cec0578bd2830b061446041c3a4b62e0a0d8c02102164a7a0d7cca51cb639cc61c419399e2396c9728c38830b167426d415182a22d6c2868b62830300841918ebe82e7175400e416f9cf205540b7815682e3141c58d416f9dd6026202acd6b0352015401e808b02021014212929108a61a420b5d30116b901560d48055170d05969078e5e816f02dc648415f885206a20aec1591b3d01162198df5008a37ba0acc43305a105161308145011d055e25792ca825749bc78290a0822b4cd41e78834822718fc2aa877702261d2420c92d48227446c3bb40f18242142c0aa8115264101ae0018db6802f011c0d140019aaa00046c184910351000615c806b1f1610a45c382d1057201ac00080170baa14c432692871a0a412c3628e79180a367c631827b208a4c0a075c2d11c71036665390371cb901ae18c806a8173476425784c50ec9027e001920f1bf9020e2128e1280d736340358b8680e70934023808280d7360c0d48055884a044a017c0031c5d005e16885d8800300040c98054800301540178017084a000202ac055038a353c02ac05502e601aa02ac05505a201ca02ac05500d605cc614405581260b44147805480d700bc1688017000210b4035807380060a3c4388bfd04f635ea035c02f002e000421682d1051e2ffc02acd8704f621c2017c055202601547d0801700d600bc02a8073002e01ac0178003176a483c715407382f601ca035cd85005f0154035875500aa3e8401780550072005c04f8faf00062e449078db6813f00bc6e14085800635ca017c055010a005c01c8faf000600bc1268b7e805f000c209802f1ae5021600b8055082635fc0c08085170101ae02a86fb00aa3e8402a901301b2027c05c80d9013e076400b80d9013e094c015800300d636da06cc09f1b8502ee0018b6c813f027c00b805508263e8405d80d916e20f1401740d9817601547d08413013e005c123802f178102ee02a8fa10826027c00b824d0176404c001802f1a5902ee7d0802b01b2132462880031f4235ca042c0851f7e114c36691d70f72153c7ef409f82e204aa039c6790cba37c40018f6111a5015602a8d8303ce027a02ac09f1f16005c02a91e51b064cf403940559b06027c02a933d012901ce00186790cba01cc46986371bc1015699e8054813f35546ce80bb013e2eaa05dc09f1b06005c04a84251ad200a4264409f970e360c00b802d0992022698181a8810f46c47dc4085824a18d47df84790d9610641664073a516234a030c27b1b2101560b780c8802f360c00189db002d013e2128dba808f1b340ae86c48037) (q (ReplayFast.packedGroup 6 0x10ec0d4800d002a053c06c840d0a4a03640068fcf1c26377419d81990ba2197c643403f81b2003468b8d25195e00fc0cc80e3081a348c6248fdb00ea04c432f80f88283005403f80d907d902f60b78d50810b16dc05e84fc802b00342198167215e3014042814f02ce2e1c00a8d95000635540768d77084e367a042c14f02ce2e1c006843301ba005674c8015001a10cc85780d9079e4cd40a08159010a05a4287816d095e106a0b6c00d00b208046f4815502d905a60068ced19a22fa4283878d0d463102042c01501b20f3c0a08159064a341499a800d02260b24042887d081a0ab20acc00d006a17f46ae8d05266a00341648cc1069e0fdc156887c8283341499a80d9079e0054006803519de000c7178053028239340b48159117a0fdc037849508b622aa0a0c01519de003421990af186603640b181792622045200ac00d006a3e2c8f48d9503023fbc00a810107ee06140a08de8830b077c6c64181801a00d48f48d5d1a0a044c0068f8b1b19044e128845b024e044a0bec14f179105c69998df482db20d4351817881eb036407a85071c2105ae06c8baa82cf03646b5401584b200520accf131e450546123824b1a39053e21281a8829304d4270412981b2000c6eb409581b20252083c0d9033d03de172922c81bb000466040d988660b4406c40db9a9a356c13d921481b306a4059800c8173198c0b9406d8cf205ca00bc0171515003e73c80dc801b06a42138433001e0034036858b08520a5c2ea828f017102be0cb91ce80db06a4083806d01ee02bc7e680d8815f03dc03680d91db601b407b80d9084a003c006843305a2036c53c8acb163a412c363876708660b4495080af156d036e036842901ee0364219800f001a0a5c168812904f60a3c06d887107462142094c0d9084a003c0068a811516299c280850f015e29fa07bc12900da109407b8b13007a49ac202929108a62b640d58ace825301b409492b701b104a60368429084a10cc168800f001a0a5c0a48171025105265448a71158a4c6c74b8b168253003c0068a6b0a022aea083c06d164103de03680d881b729ac1228aba81b3003c568406d80da367205cc0b110e101b6007800d052e10a421982d1051e01b42028f77205208e442080b1980a01e613d8d9e80db003c6b540678a0e3cba007cadb001e0522023c13504224272019c18d0ffd003e56d803300f210cc1ff8027001e10e414b876700da3d5c781845300ce011c058813525ae023c31882411f7902c60198433001e0a5c03c806d00ce011c2bf83ff004e3d5c22984390ece3c0c3b290b707a202c401d808d0482165c3188bdb255a420460140b18866003c14b807900da019c83a857f07fe10e43b28003216e0f440588bd9084a4ab45f9406788660a5c03690b71871011e1ff80271eae42dc22d8c2a806702e453580790866019c14b806d000602e4019802d01b246dc2638047150e29fc28784251515036603c8add017300cc03c843307fe003c85b8439052e1d9c03686c716763ca4660403380f2019c01980b914ea12f40c1802d01b203dc126857f236e131c79c86cd0d8a1f0c73c87cb062a428206cc07908660a5c06d40b9a16e10cc14b806d167642dc01383ff08660a5c03692fd180d00ce219807900ce0a5c03680d9020e29dc5388a67006602e4539410780f2019c219829701b2000c036802d020e04a45438425151e2a245458507098d04a603980792325041e03c92fd1eae116c58a40f780f22c8206cc433052e01b41ff8027216e10e43b386c701ee036459b40f7a36e06e477940e7822e0312060c3cb06ed01e656d80f7020e003c03c812902a23304060854f01ce3a9c0a74151831e04ec82a8003052e009c1ff80c11eae153c22980e70f261ed41a28d5b19fa35d46be821d0755053e1ff84390eda1c740018d5b0e4233f20a4c107000610cc0754129820e000c01383ff1eae116c6b9410782ba003c85b8429180903de5c3807980f2003c07b81a7048201fc001829707fe10e43b383030cae14fa07bc07900060ffc2248d7280f3003c21982d100f210a407b802707fe10e485b90b50ece090412483030cae2fe203cc00f08660b44214807901ef069c60483ff0872059c3b282990ae501e685b8c0107fe10e43b386c71de603040138f57216a091403c85ff07a2130407b40cb826a3fbc1308f2b01f23d6407e838b063a17842f380ca818f155410540b78aaa0c4a019c0030065019e0078ada80671094537400f9aaa003401383ff07ae10cc0838067001e10a4019826121ae023c6608003010610b41b3918d0ece1d0c1ee854f0b5a105c8bd40838b9619342d54069826a42740a484e080670034033800f08523a64019405b800633f2019c00307fe05ac6bc400f80ce041c0068069085a003c001842900660d9c8c687670d8e3ca40c740338006172c0198bb10abe153c68d400f885a10cc16883ff07ae10a46608b870006016c20b80831c7a38cc286800e81070ffc21982d100b610e40d3876704821b1c18186dd0cae19247678fe30642229c4428335265237ba019c64d07fe1794282918d091200ca034c00d01063672033cc0500d202dc083800d0252053c02183ff2612098401380d520ca468403385050a32153c1598bcb018e328a0a7d0d7198104a60218069016e041c00683ff02524c2472d814f04b2) (ReplayFast.packedGroup 6 0xdc001800701da2772003cd55007e024c01781c107ee013c003800904b600348978037030644b4062805b00a6109483380d301f1016e0018183000e4af43028e3b0b9602fa027c03f012600bc0e083f7000e002412d8083001a00dc001804f00a6109483380d301ce03cc72f404f81ce38ea01fc02f000e002412d80370006036401f804f02ea37e47058e1d084a172c709802900e1013e017857d006d00fe01b8003000e002412d80830112026c01740379982001c219800d0002002412d822f006e17141fb8ffd0872010477c876502ee0aea016c009014e001a015c5cb21a1007e1cf871280130574015801f001200b40278425005202b402d803f01da34d202dc183086603a4048404f805a0024015801f00060364027803f1a3e3c2c696404f800603646d58f0b00d500b6004801f000e0034016804f01da016c031806706964bb421d87651cf24c3c850406781da09ec6f792150e3a1db49028d8a80c7007c02780ed170a016e027801f0006001c0068425031e018c1a5805b08761d9473c90a1029a316a02dc4250012016c00f4063884a007c01680090056000c03180a10875018e212805b800614546b9404f803e00b4004802b030610cc02780e908761d9405e801f005600240168d53009f000c003800d084a2e440358363006a481427f80a0805b0024015801f000e00340318035013e09ec076805b00a610942068d350a2a0b8c9028c4f0eda1dbc27f871d0e0a37bc1cd8121054a41f40ce40098056007c001800900ce00b4042803f009e0d946e640858012019c016802b003e000c04280ed0b2633f2042c0031a1e10941b28d1280cf0024015801f01b2032401f8d4a8013007c003800d001209ec0768d0500ce00d48d68095010a37ba04ac007001a019c01a91ad003e34140048003084a378c13d80858736090c90a921f0e361c6438e80651cf21db4745843b000a062405a4067803e0024076817c80c702ec2128094801300241e880070056007c001800d013e2e5c027806300a610346a9850f02aa4a8404287650cc639e46ea80990c9a14a42d98149255a318a031c007001a00d48d680031b72028495040098056007c06c80d1001209ec033806301da35a2031c007001a00d48d6800301b2109428e81290736090c90a82c90232487c38d814d0e66018c63f4067820e1094033400981b22e3c06c8007000636ac2128db102aa143c006840d00a64a849808765010a002473c8663013237542d9864d0a524ab40a48c6881a300ac064c01f0006036468f8d0d084a03b4692403f8a02412c12286cd0d8a1c7473c803e81431db438e80da813f00ac67b4095803e2d9c0768b7280cf03645c780ed175100ae015801f005e06a4212802d06ca3652017c00d05d2001a015c43305a203646b7801f00ce00bc015800301b2358c21283651ad1022606c850f0a3237f42128e16805f019c00f8003000e03640068d1f00a610942068d250a1e05549508fff010a047c08e86631a46345c0178d2a810b1db43b287c30eb601fe35a808480cf003406e8006803f3304044801f00ce025400684330002024c0e083f701a236349a0816480cf036403f802b012a027c033843b1d7e4a7c3b282411cf20034071810101b210cc006800101ae12341db81ad0296026413a865f0575019e03380f51c11027e06c8003084a027c6fb40958866003400080930ba205840a581011ffe10e41fb80c91f9d01fe00180d91a46347c21282f4803f007c219800d000200a493d809303820fdc06880951b42365419180a0803f0364219800d000200a493d800300fe043c088801f253e04041f98fa90349007e06c8433001a000493d833b01b210cc0068001000610940688dd707ee007a088c0d908660034000927b000e038c2e583c30c9a020c29d85d111a635640d0833e821f036467d40c9801a10cc000822b01c6001c89782d10b9614dc2e881610192197c0878146812b0364219800d0002001c168809481bb44bc0b540958b9640541e185d1047e084a044ccc1000e003421982e90001018e3a98148802b053482f40079b3a00540448063001a10cc8578007012a109479486c70ece4a8461940958006018c0068433215e001c6124089801a00540318089086642bc0038be88113003421980770001018e00a8063000e022421480948113000c219800d052e000406c8c1917ca10940c38c1a80c70364006843300c6050c163406381b23074003c015000e059c01684c700c6143c0444063801a0a5c21980dc807f09ec850818b0545001e00a800d086606a40298007007e00046678425081a37340889066807f001c0d48015007e0034029806307ee01dc8338cc101a6109407cc0f31b2900fe00381a9002a00fc0a7800d00a6103483380d30306036429283731c2500fe00381a901b2336c79d800c800f06a40038433001a000400a8d05199e43c436384250ece4a846e640078352005401f8077005a00340018059266a341412990f10d9a1b143878e790eb633048fe84251b2a4c8c0aa850f000e012404c81cf03a20bb411287110dc60df427e84fb088e11ca01fc14f002a036401f81831a0a43c436387670a4a10ea01fc0d90282053c00a803f1a0a336c015809300fe0364006927b1c26382c05084af1c3a454c0978160807f00540d4814f028200fc87886c70ece))) (q (q (ReplayFast.packedGroup 6 0x24c013814700ee070420e80c2804f009c6aa40978242374a013c081097a01540134081802e39cc2728093021602042298465190e49e47f383fb083a45ca040c081002e39cc29a802109b618c404b814718a9025e0108121002e39cc04b8535013e0294973804507c23114639854f04a60cdc2bf8598814b3224634910702d204f426e409f802e39cc652801702161b74362874d1cea1b3c7f383d100420484739809709ca01dc10484f324a210740c0409798ea051c0228cab00ee322a040c4bd00aa025a013c4e50a6a048400b8029250e04c4870925b0c62029422980b30102389432686490cde009c091816d0d8a39e4740814b013e0a02013cddf1bea10746f280271fa102ce29a90e10262029494384e50242005c0d1824d0d8a39e4740814b260e402404f828112ea048c1a98d60813f11848d44097802e39cc0908ca6810304847314055802e010c014848f1b1a367402a801700863a2c36986c70a6a00a4712808080ab005c0218e8b0da61b1c0b6827b0052123c6f88055012e005c0e980b307f610746f1409780860abc745405582da0d5492d810b21c6091467c4021881e048404b83f7002e102470d8105012e005c0108c871ce6107c7094021812e03a401481211c3604a46d985351c320fdc00b813100423e646ee86c700a900861db812f0041025e0748017021214bc04b83f7012607040908e631ba6027c2048e38812f04241fb8093038202cc13d8dd108121e6c6dd9313012d04261fb8093038211240908e55016609ec6e440e981d2005c1fb8109016609ec04981c11aa904260748409081e14d41fb8017029e04242e6841f2566384c6ee8e730246321c098881e8213005c0148df91b663f1c0a0844d0daa121c3a891390ae206f40848ddd02db048c0b6414f81d2102420783f7002e041620f807b1bf2382c70983d3024a442c257814e81d3103c09083f701d2128c70d40e9881e048470d812107ee005c6e98093016202ce01487e706561b4c36387431fb21b7200bc01700a22b6a039c12115e5005e04a82d10126005c05981050861005e00b8084808b14bc8838f7f08ca3d2c1f084db027a011200bc093036e005c03b8073038203a40d7841d160501ce04980170382005c1fb8073028f17349264073836e025200bc1b715d206dc0d981210052024c0a3858b002e01ca0a3c1b7028e107404a4147836606dc0a381bb036606dc04a8ad3032214d40dc81250216389456b41bb836e2b720dcd0270fad06de0288070836706c4090805100c506c60908b228287000405e4073800201cc05e41058772000206cc4af024a18d408240d786ae036202dc05b007e026c0a180d6835f0fec59041ad80a200020d5c04b070a36520d4c41f00e1069e65a8cbb1d1232b20d2c3d11f850686025835b1b15008601081b2833f441489580b506ae03b2061c3fb1c6d009e1fd802700861d243a0874b0ec239e43a686c31d023a14928914d09da13dc14e868e813f009c8db86c90d7e1b143a68e79049a010c03d84df0966494413c827701860f4412683fb204206ec81f91510d5e08847ee408d8126022c84e808d027e027c0bc9221000620ba0cdc0d502aa3cb4834819a833b0fec013804323560524229863107b61d243a0874b0f7239e43a686c31d0a083c928914d04ee0a64237859708fa166a0ccc13b029b4d1468240ef8146040c0a680ee832f0d6c6ca419380a233020c7c05119d9050e05181030c45027e04f81428317046429e418986ae02620c3d335010906167c58094804300840db418198d640dc6dc417da66a384a0bbc0ed242600ba0a9d21301d904461cd8110809315fc13d839b04961a647b6921f0e361c640aa81531e0639e43ae85970a7241fc74592f50f96154402492350fe215da007c75d001d027e0a6809e82eb31dc7b68c8882df40ec16b86112345059613d816482db0924871416b827244a20b4cc7708ce32320b3c5550eee09448e24165a05221020b0c27b0afe1f2c2cb921705460e9c39c923682bf19e40af40cba3ee032a0afc5af0b810206085808082bb0a3c43741598f122762039c03700e603a20a7cff30d8a39e438385b10fcd051e2758ad28043034c0a5802121a9050e12b80d8802f46dc36686c50f86003c20f8016828340a41a3412980e63862090c42105a1047e0128043043a40ca08ec2d70c16184496b4111864a060c0a6882b051621aa04fc155013d043e2968654820f087481840f9955e33741c18cae81eb0d7c29c400b84a20b2400581d080bf3f1c36c87c301c213c43e540038006017a079c003096d03b60018de681d7000c67440e980062c32073c0031b09038e0018dac81bb000c6e240db800636fa06cc00319c9035e0018b0881a3000c6ff40c98006381a062c00319b102fe0018e04817b000c58740bb8006390205ac003190102b60018c5c814f000c64b40a18006312a04fc0031925026e0018a9c8133000c636409580062b52048c0031a9d02260018d7e810b000c6b240718006360a035c0031b11019e0018cbc80c7000c6c3405b80062bf2029c0031c45013e0018b06807f000c558403780062b92017c0031a4100b60018ac2801b000c699400980062eea003caad24262aa2001c15f180a002400684330006014c016840d20ce034c2128037000e0b440798e5c8007000c21980eb000f) (ReplayFast.packedGroup 6 0x6c040801b00b200cc67685af1b3a001401580028067006c02c8d9d000a000c02a844d197e14d420e809b1e42382a004d32104f600ca001c00900aa006c0738089000601d486180ec80eb048403180750122000c7c5824306f20252001c06700f201d409081bf03060aac0768087023a000c06e8f6307360b2406040038126060c1558121051e03cc7b183cb000621aa043c0750556021c076407980f204fc076813500ea021e0498121051e018c0798091022202b203cc13b198101d686b8067225e01d48288135012a421c05640758da60194155912f019603b404a844b015901be00d808880ab341437f80048083006c72a40338dae1e4436c87c30cc614440aa86b51f49009e01883fb0d350086021869b01aa0fdc3a7906a803700140198e991a0a01c400280330042006c013806f007a103c20f929107ca0efc4c784530a9e040402a80411b350156038841f00a901be038841f00de015601380551cb501be0378027000a01c40198e990042107c2bf817d1cbe384c31a808680df009c03880330036263c00a841f07ee2c6c84b8e12804f006c1fe801b02aa142c0388005006600840c184bd004e103c19c8e9d131e1cd4120806f0afe02c410f8df480df12f402a803300e20014013840f131e006c0c183390e6a197474c816f02aa00846f882c915ba368c331863901be285c1c9897a804f006c28584af00e200cc08d8027131e00541fb911515ed009e013801b0236142c257805500de2c9c05b8afa80df01540198021000a01ec0f08df51c3a01e46ce40278036046c0aa84af00aa0084013878f1e924b4c7b88d6c80ab01c4002803304c2015c03880050066048400d8183097a024c84a80130b9a4144130841f225e3a6407d835d25fe0514037929905ce0152037c41f01ee015621a80fe806701c420f80331b2901060ac8516806b0e3c85282928067006c0aa850b09ca00840908071000a024c6aa827b214203c436b8791004e00d4019853302b900ce6fa828f030620ac0bc83091dba015404e803310d500d600d8d550042055485086d70e06142c002807123de10547aa8035048204040ca80d300de01d4020821503ad026e20784768037036456d800500e233040d480d9097a006c04d8d9d1aaa3a640b58d05019e37bc08982c90c7e384c01e840f07ca05bc2b78880819f00140388e991a0a048420e80cf04a218fc2578113024e35dc0728e1b081e0d82072c57f000a033c74c8d0504a218fc257807b1d5e4392067c00502d6357204dc00500e2048425e802b812635548618ea7201e09842e685a900ae182494e865b005603941a0401b800a036414b801b1b3a3a9c682821d0242024c11c828f0072210200dc00500e2330420e81a90242006c04d8ea5011e04e40968151019e18fc433828510a60b2468240cf9a3a0424082409b800a01c420e81a90242026c0678105021637940848e8903fd042e0bd8d7b1d1235ba084cde5241a31f2082c0051c6637bc744817b1add033e04d80050352048406780af9cba048405740cf8c7e087409681270592208c40482d3101d026e00281a90242026c6cc8d0500763ed4057c35718cd026e00287231a11006e002807b019e3f1c2bf83830da61b6436d8f030e3a1f0c8c081050482482404d859702c2086431d84af034a006c05741059d4a341207cc07b01f242a40708aa881d337546598383157103660c9807081870f441e98cd68167048467940b181621d6c01340b18f021ecc4ec83b308bd026e8468fc6812f198c0254079895e0f442bf8078800309ec7e390a1208a026c000825680f3423c8e3405582663f22002c005170d002600280088097010c13d91f88073024c0588d54805316bc0a083f70882127c2704027895e49fa002c071083a001200bc12119bd001600280171981005620a898e800b009c02a8015009600147d08ad2802b009c0d4800500aa01c400a92e71f4200a41ad8def049e2b1a014cfa103e62b6200ac07100aa001400a81370a4e3d2a00ac015004e06a4002805506b63e8455040278352010c0cb4005835200840148079000a43743628d750eb639e4013400580f2389c0aa807100aa103c08b80291e520d6c7f386c90082001457f86e1082200e47f8806e80f300a40d581a080ab35ac02a8d5500f2012c1ad809680f301e409080710126149c0e083f70352263c71d8e2f02be38e203cc079012d029620f8d8a812f07c403840799e521b2c74886c51cf20554969836c80ab0154090807880ab015479486c51cf239f402240559e521b1473c93210fae01c420f8d74804f142c257815502ae4a048564015822e00a400a401780e2005c02a80218242367a00bc41f0242005c72e8021012e051c8838017004e04840148e551cce03647314097802e025a04fc3d10411005e04f8d55002e442c3628e790fce09d43658e910d921afc36687b9024a3f9c0a5841f0a6a00840218029220e02942bf8f3501660edc0da80d300ba085415d824111923682059c1711bdd02960108535028e441c00b910b0d963a44092841f1cb639cc6d1838d0a1231940f28df0813f009c6c6405580aa005a040c1211ca9015602a91eb1f8d01de0908e1a804f107c0134045824238e2013c045004e12f40908dcd00aa3972022c0270042051c022841f1c2601dc72d40278102496c6b58021002e)) (q (ReplayFast.packedGroup 6 0x34002801f1bea008412b80128043000c000800d0012149c0168019000a058c20e8ab9033a338a00fc003242604fc7aa80e88013000c005802d001a00040908093001209ec99081db0db21f0c3e58527051e0132004c00d0002149c00280091eaa3754288800b0cc6055400c800d09ca0484049801f02923b3c0f7895906123b7404e8a3d031a238200fc005000200247aa8003005a002c2bf83d1200a2a5c013841d18d500260058019001a0004002813f0796149c004400b805a00640068001000a1394049803502aa002c6ea85270a2200848f78f5502c6488409f801e804304840008aeb004e10746de400b806a0554010802d0032003400284e500060484049803707960e7c005802503363d5456580c700e500de01a800d000a048409f8f5515be066c6d24021804200d600c80b280430064006800524260f2c1cf800d000a484c000800b0a4e144444b400b82aa0064006800509ca04840498df5023200940058f5516510026272800302420e7c0048dd51b52198c31b8511147a3b3c51d400982aa000c0108009070100b60068001000a00b4017d29b00ed00b60008005001a0064293929b1c3a057c65c402ba25601a2010c6610041006e620924919ad006600680051d52006403b8005001a088c682800d000a00048bc82410276000c2aa852f09ba07ec99d4019801a00140009179048204ec29780030afe006c0158019000500ae00281990019006e002800d1d5235aa00cc55509ba114c2ca8ea30eed003600d8d8c8017055406a8f6f1e59000600d80890002019c0908063000a002c001801907a215fc802800c803b000c1cd802a801b058c056400b801a025409080630016000403340139882062c3ee4011a3560524229863102cd002e001857f003200c41e8800501aa1a6c7968027200a0fdc36986d700ca1c2c381800b01da17f42a6801100d63cb436b87910db21f0c0aa85110cc601fc029400b82aa006401883d7000a000c08c81950a0a02b409a91ab1fde114c0c3800b1a09003600c80050002000c090800d213a022c09f80ed002606241ab80a700923102009c003024202f401f8049006d00360008019000a000c090803b001a02f401f8037005a0554095400d800a00ec000801900620484021801301ba03ac00680d5020e3cb2009c043000a00ec001801907a215fc747801301320e0c0504013800a004c0008093003213940908135008e03f401a838b02fe0334048800300be09ec4364019800200142728003003a00e4048803d003201641c180b5005e00ec84e403d800604842c5803d00da023201cc01d000200142728003009e006406280e304f6002499080c90db21c747b68038803b000400284e5003a0214027c03d1f424214900805a803b008c002800109ca007434d83f7249e021200ec0c5007a17f4076920101ae3102000c005000201bc0c2801d01223aa40cf401d800a0004037818500860074001812107a2013c06e923b0131013e002806f003a44ac07680ad00060f44090815b021a1f742bf80628003139400181210b160a5c0d68001009e05ca000c2970006162c2728121003a015c05c800080b3000c1c1800509720d5c07081768003000c14b87cb0f8a1b6c00040578006048414b801d000a050c053804323061b4c36a83571e061d0c35f80ed2426003412392c30a460fdc92780be803b001427280030242162c030807500ae06b42eb8091003a013c29590e1250e114c3188063035a013c001857f0cc607f4025805902a600b2027c0030242006c027405780ae001203ac4e5000604842c5801b00ea175c00e807901c6496c06d4079803601d40d68003024201e4027c0bb009e15fc04b4079a4b6021203ad10500fa0342030c4e5000a19e400181210b16015c0b94059800604841258063001f000c7de800f0f65015e00d9105011101561e89004809b139c43740418146077201cc54d01d900ce01d92108057092c00191bd001e1c62012c13502f220ba010c27b243d000e01080030a4e0484012818300423674001800500aa06fc049802b006601540df8003000a3674010812100820aac0128183079600e2020d29b0c9a172420f8ff90b4a43a494e8497009900e600280211b3a0aac012800300820e7c01c40418c9a17247fc81f721d100e60498121051e21ac0908038805700140018d9d0042048415580250306024c8978415051e11042e4839f079600aa019c52705564a6c13090510b9a020c02b85a901f6194c26c83051dce15b425485eb079246a2012ccc1000a00846ce809300aa06fc01985af004a435c14782391aaa06fc0b28ada806700940108d9d00060014090852705562b7c6b08069083e02ba012c021000a3e2c66040218006006c012818f004100960c181211b3a00140018093004a17342e4802123de3d5483b9221051e0e7c015c03910d50086010801b16250096010801b1626060c0908d9d000a000c00d8093225e4c5c83b828f073e0f2c43580611aa1008609080750056016402080330006008420e8078804301540128d9d000a000c82885cd0202008203cc01b1b5e009c6db40758056010403a805480b3000c00d80a4806700ac02a803300b201d606a811e80b3000c0028d9d201e006c20f8dc6806700ac0218055037e006c0028d9d201e016498d8f2d0daa1afc06a81cc8057) (ReplayFast.packedGroup 5 0x71084630140d48d95000a0004006800b02c6001c94d8af7000a0004006929b000e002c0048db3001e00340058005026a000c1c1814c801f001c000800d005e0012003c001001a002c00280090242003c6e98003000a00340058001000e14b4004810f001e36a42bf8011026a0532007c00d00020014005841d000e14b40a48631021e00240b18003002600540ce800f048200cc188401580020034003852d000a002c8d58453000607f40a48631021e003c120824b242200ec68c401380021074002800d0016058c0018121008a2c8c0138e891a0a088c679400b8002001427280030242024c005801300a23d5420e817904ae040400a84b9230a1bd400b83d1003e1f742fb812101de33ca00bc0050002004c7aa81010016003494d8051012613940bc8257002a028c20e8121002e36ac054873e802f461437986d70972048400c801701de37ea00cd32104f6006a00ac121194e0484049828f18e209ec4154013800a0004006929b0016004c00a91790446090411c8aa318e2000c2c583cf024240a4904884b19161554629401580260014000800d2536000c09082571882005400c8a9b154a04ac00e8a9324262a6200cc0050002003494d80030242162c02180231e5a035436c86d50e3a1afc02e821d00323124645921304f605d200cc0230086035479686d50d7e017410e800d000a000c0908ca71a0a01249098c7a802b004c0058c7080270014000800d2536002c00181210972005400c801315d62b8c555857f00a9004e0028001001a12e400a801902b64a6c001858b004215fc13d8041155e03e41e8921300262ab2010c0150361006694d812122f2088c1208af71646000c03d83d1266a1c2200ac0230146056c0028001001a002c0038e8106b20d5c36a810102061afc00c8014803f027c001401982024a6c2968003083a023c9a28241003200a425281a707e100666d480ab2411005609080b30446374c02181211be615747a991188017000400680070a5a00142e7844107ee10748958e99000604842c5929b0016005462080c30742336c01883dd0e8239d495691850afe043466a4015827614ec24c90fc80170014000800d2536001c29680150b9e11041fb800b190e419457b400b800a000400680031d32001c29680150b9e11041fb8031266a1a6c1ee87411cea4b22003c00d0002001427280030b16024c00c802d07ae001c74c800902f2095c08a40098a4e00aa003c0070012006466740078012000c005857f005a0f4400c800d000a162c03d827b003e198c7d2804b0f7e3c0c393926f01ea12e46208163000d007e0048003001615fc01683d10032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27409 : (runProg 6 (evenMask 217) (s27409,get4 s27409 0) p27409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h85 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u10 := (R (R (R (R (R Z7223 u21 21) u52 52) u74 74) u85 85) u116 116)
  have good : Claims4 f s27409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4741 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z5597,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1840 u44 44),(R (R Z7101 u21 21) u85 85),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2973 121),Z7743,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4836 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1180,Z6734,Z1180,Z1180⟩,⟨(R u108 Z2251 108),Z7354,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3270⟩,⟨⟨Z671,Z5089,Z671,Z671⟩,⟨(R u91 Z1425 91),(R (R Z6852 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R (R Z7495 u21 21) u85 85),Z2418,Z2418⟩,Z3471⟩,⟨⟨Z776,(R Z5273 u56 56),Z776,Z776⟩,⟨(R u91 Z1580 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2706 37),(R (R Z7607 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4765 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z5662,Z1006,Z1006⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7135,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u57 Z3106 57),Z7771,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z406,(R (R (R Z4864 u8 8) u56 56) u72 72),Z406,Z406⟩,⟨(R (R Z1224 u8 8) u56 56),Z6774,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2268 108),Z7389,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3308⟩,⟨⟨Z687,Z5116,Z687,Z687⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6878 u52 52) u116 116),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u108 Z2466 108),Z7523,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3570⟩,⟨⟨Z807,(R Z5386 u56 56),Z807,Z807⟩,⟨Z1623,Z6990,Z1623,Z1623⟩,⟨Z2794,(R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116),Z2794,Z2794⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4785 u8 8) u72 72),Z88,Z88⟩,⟨Z1095,(R Z5747 u56 56),Z1095,Z1095⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z7303 u52 52) u116 116),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z3180,Z7806,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1251 u72 72),Z6796,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2336,(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),Z2336,Z2336⟩,Z3355⟩,⟨⟨(R Z718 u74 74),Z5159,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1514,Z6920,Z1514,Z1514⟩,⟨(R u57 Z2497 57),Z7559,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3632⟩,⟨⟨Z884,Z5457,Z884,Z884⟩,⟨Z1651,(R (R Z7023 u52 52) u116 116),Z1651,Z1651⟩,⟨Z2889,Z7662,Z2889,Z2889⟩,Z3823⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4807 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1137,(R Z5869 u56 56),Z1137,Z1137⟩,⟨(R u108 Z2144 108),(R (R Z7327 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3210,Z7846,Z3210,Z3210⟩⟩,⟨⟨Z608,Z5041,Z608,Z608⟩,⟨(R u91 Z1381 91),(R (R Z6817 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7457 u52 52) u116 116),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3415⟩,⟨⟨Z747,Z5182,Z747,Z747⟩,⟨Z1544,Z6944,Z1544,Z1544⟩,⟨Z2584,(R (R Z7586 u21 21) u85 85),Z2584,Z2584⟩,Z3668⟩,⟨⟨Z924,(R Z5505 u56 56),Z924,Z924⟩,⟨(R (R Z1759 u97 97) u102 102),Z7065,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u121 Z2931 121),Z7699,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4752 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z5607,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1849 108),(R (R Z7105 u21 21) u85 85),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2977 121),Z7754,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4842 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1184,Z6742,Z1184,Z1184⟩,⟨(R u108 Z2256 108),Z7359,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3277⟩,⟨⟨Z675,Z5093,Z675,Z675⟩,⟨(R u91 Z1429 91),Z6858,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,(R (R Z7499 u21 21) u85 85),Z2438,Z2438⟩,Z3486⟩,⟨⟨Z784,Z5297,Z784,Z784⟩,⟨(R u91 Z1590 91),(R (R Z6968 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2722 u21 21),(R (R Z7611 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3747⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4769 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1018,Z5677,Z1018,Z1018⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7148 u52 52) u116 116),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z3132 121),(R (R Z7783 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4869 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1228,Z6779,Z1228,Z1228⟩,⟨(R u108 Z2272 108),(R (R Z7394 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3314⟩,⟨⟨Z691,Z5129,Z691,Z691⟩,⟨Z1502,Z6883,Z1502,Z1502⟩,⟨(R u108 Z2473 108),Z7529,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3579⟩,⟨⟨Z819,(R Z5412 u56 56),Z819,Z819⟩,⟨Z1631,Z6996,Z1631,Z1631⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7639 u52 52) u116 116),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4792 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,Z5796,Z1109,Z1109⟩,⟨Z2086,Z7310,Z2086,Z2086⟩,⟨Z3192,(R (R Z7813 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u10 Z1324 10),(R (R Z6802 u52 52) u116 116),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2348,Z7426,Z2348,Z2348⟩,Z3375⟩,⟨⟨(R Z723 u74 74),Z5165,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1518,Z6926,Z1518,Z1518⟩,⟨(R u121 Z2523 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3639⟩,⟨⟨Z896,(R Z5469 u56 56),Z896,Z896⟩,⟨Z1655,(R (R Z7027 u52 52) u116 116),Z1655,Z1655⟩,⟨Z2899,(R (R Z7674 u52 52) u116 116),Z2899,Z2899⟩,Z3833⟩⟩,⟨⟨⟨Z182,(R (R Z4812 u8 8) u72 72),Z182,Z182⟩,⟨Z1141,Z6716,Z1141,Z1141⟩,⟨(R u108 Z2157 108),Z7333,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3245⟩,⟨⟨(R Z612 u74 74),Z5067,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6825 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2386,Z7466,Z2386,Z2386⟩,Z3432⟩,⟨⟨Z754,Z5190,Z754,Z754⟩,⟨Z1549,Z6948,Z1549,Z1549⟩,⟨(R Z2589 u116 116),(R (R Z7592 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3691⟩,⟨⟨Z929,Z5535,Z929,Z929⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7078 u52 52) u116 116),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u121 Z2940 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4756 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R Z5647 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1857,Z7115,Z1857,Z1857⟩,⟨(R u121 Z2982 121),Z7758,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4847 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1198 u85 85),Z6746,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2260 108),(R (R Z7366 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3291⟩,⟨⟨Z679,Z5099,Z679,Z679⟩,⟨(R (R Z1469 u21 21) u25 25),Z6869,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2445,Z7506,Z2445,Z2445⟩,Z3508⟩,⟨⟨Z796,(R Z5323 u56 56),Z796,Z796⟩,⟨(R u91 Z1597 91),Z6973,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2771,(R (R Z7621 u21 21) u85 85),Z2771,Z2771⟩,Z3754⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4776 u8 8) u72 72),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1029,(R Z5702 u56 56),Z1029,Z1029⟩,⟨(R u103 Z2009 103),Z7162,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3158,Z7788,Z3158,Z3158⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z4874 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1234,Z6785,Z1234,Z1234⟩,⟨(R u37 Z2281 37),(R (R Z7407 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3319⟩,⟨⟨Z701,Z5135,Z701,Z701⟩,⟨Z1506,(R (R Z6888 u21 21) u85 85),Z1506,Z1506⟩,⟨Z2477,(R (R Z7542 u52 52) u116 116),Z2477,Z2477⟩,Z3596⟩,⟨⟨Z826,Z5417,Z826,Z826⟩,⟨Z1640,Z7004,Z1640,Z1640⟩,⟨Z2819,Z7647,Z2819,Z2819⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4799 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R Z5812 u56 56),Z1113,Z1113⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7316 u52 52) u116 116),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3200,Z7836,Z3200,Z3200⟩⟩,⟨⟨Z560,(R (R (R Z4898 u8 8) u56 56) u72 72),Z560,Z560⟩,⟨(R Z1355 u89 89),(R (R Z6808 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2354 u38 38),(R (R Z7440 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3382⟩,⟨⟨Z729,Z5172,Z729,Z729⟩,⟨Z1530,Z6930,Z1530,Z1530⟩,⟨Z2547,(R (R Z7572 u21 21) u85 85),Z2547,Z2547⟩,Z3645⟩,⟨⟨Z908,Z5487,Z908,Z908⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7032 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2906 u116 116),(R (R Z7682 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4822 u8 8) u56 56) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1145 u85 85),Z6725,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7339 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R Z3259 u123 123)⟩,⟨⟨Z643,Z5072,Z643,Z643⟩,⟨(R u27 Z1400 27),(R (R Z6835 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2394,(R (R Z7483 u52 52) u116 116),Z2394,Z2394⟩,Z3443⟩,⟨⟨Z760,Z5205,Z760,Z760⟩,⟨(R u27 Z1559 27),Z6953,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R (R Z7596 u21 21) u85 85),Z2594,Z2594⟩,Z3697⟩,⟨⟨Z933,(R Z5582 u56 56),Z933,Z933⟩,⟨(R Z1788 u39 39),Z7086,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2947 57),(R (R Z7727 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4761 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,Z5655,Z995,Z995⟩,⟨(R u37 Z1885 37),Z7128,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7763 u52 52) u116 116),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1202,Z6768,Z1202,Z1202⟩,⟨(R u108 Z2264 108),Z7383,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3300⟩,⟨⟨(R u10 Z683 10),Z5112,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1483,Z6873,Z1483,Z1483⟩,⟨Z2455,Z7513,Z2455,Z2455⟩,Z3545⟩,⟨⟨(R Z801 u8 8),(R Z5359 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1615,Z6979,Z1615,Z1615⟩,⟨(R Z2778 u38 38),(R (R Z7625 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4781 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u116 116),(R Z5734 u56 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R Z7167 u52 52) u116 116),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z3174,(R (R Z7792 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4881 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1245,Z6792,Z1245,Z1245⟩,⟨(R u37 Z2291 37),(R (R Z7413 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3341⟩,⟨⟨Z711,Z5150,Z711,Z711⟩,⟨Z1510,Z6896,Z1510,Z1510⟩,⟨Z2481,Z7554,Z2481,Z2481⟩,Z3614⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z5441,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1647,Z7010,Z1647,Z1647⟩,⟨(R (R Z2829 u39 39) u56 56),Z7655,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u8 8) u72 72),Z141,Z141⟩,⟨Z1133,Z5841,Z1133,Z1133⟩,⟨Z2134,(R (R Z7322 u21 21) u85 85),Z2134,Z2134⟩,⟨Z3206,Z7842,Z3206,Z3206⟩⟩,⟨⟨(R Z590 u44 44),Z4965,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1363 27),(R (R Z6813 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,Z7445,Z2374,Z2374⟩,Z3388⟩,⟨⟨Z737,Z5177,Z737,Z737⟩,⟨Z1539,Z6940,Z1539,Z1539⟩,⟨(R Z2565 u52 52),(R (R Z7578 u21 21) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3656⟩,⟨⟨Z920,Z5494,Z920,Z920⟩,⟨Z1726,Z7054,Z1726,Z1726⟩,⟨(R Z2910 u116 116),Z7691,(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4827 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1156,Z6729,Z1156,Z1156⟩,⟨(R u108 Z2198 108),Z7347,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3264⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5079,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),Z6845,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2403 u39 39),(R (R Z7490 u21 21) u85 85),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3462⟩,⟨⟨Z772,Z5221,Z772,Z772⟩,⟨(R u27 Z1566 27),(R (R Z6959 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7602 u21 21) u85 85),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3719⟩,⟨⟨(R u27 Z938 27),Z5590,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1819,(R (R Z7096 u21 21) u85 85),Z1819,Z1819⟩,⟨(R u57 Z2951 57),(R (R Z7737 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R (R Z4033 u8 8) u56 56) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z5601,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7102 u21 21) u85 85),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2974 121),(R (R Z7744 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4838 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1181,(R (R Z6735 u21 21) u85 85),Z1181,Z1181⟩,⟨(R u108 Z2252 108),Z7356,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3271⟩,⟨⟨(R u10 Z672 10),Z5090,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1426 91),Z6853,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2431 u109 109),(R (R Z7496 u21 21) u85 85),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3472⟩,⟨⟨Z777,(R Z5281 u56 56),Z777,Z777⟩,⟨(R u91 Z1584 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2708 37),(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3743⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4766 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1011 u52 52),(R Z5668 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7137,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u57 Z3112 57),(R (R Z7772 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4865 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6775 u52 52) u116 116),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2269 108),Z7391,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3310⟩,⟨⟨(R u10 Z688 10),Z5126,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6879 u52 52) u116 116),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u108 Z2467 108),Z7525,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3572⟩,⟨⟨Z809,(R Z5399 u56 56),Z809,Z809⟩,⟨Z1626,Z6992,Z1626,Z1626⟩,⟨Z2797,(R (R Z7631 u21 21) u85 85),Z2797,Z2797⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4787 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1106,(R Z5748 u56 56),Z1106,Z1106⟩,⟨Z2064,(R (R Z7307 u21 21) u85 85),Z2064,Z2064⟩,⟨Z3181,Z7807,Z3181,Z3181⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4886 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1252 u72 72),Z6798,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2341,(R (R Z7420 u21 21) u85 85),Z2341,Z2341⟩,Z3359⟩,⟨⟨(R Z719 u74 74),(R Z5161 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1515,Z6922,Z1515,Z1515⟩,⟨(R u57 Z2499 57),Z7560,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3633⟩,⟨⟨Z885,Z5458,Z885,Z885⟩,⟨Z1652,Z7024,Z1652,Z1652⟩,⟨Z2893,(R (R Z7663 u52 52) u116 116),Z2893,Z2893⟩,Z3824⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1138,(R Z5870 u56 56),Z1138,Z1138⟩,⟨(R u108 Z2145 108),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3219,(R (R Z7849 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u108 Z609 108),(R Z5053 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1387 91),Z6819,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7460,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3417⟩,⟨⟨Z751,(R Z5187 u56 56),Z751,Z751⟩,⟨Z1545,Z6945,Z1545,Z1545⟩,⟨Z2585,(R (R Z7588 u21 21) u85 85),Z2585,Z2585⟩,Z3670⟩,⟨⟨Z925,Z5507,Z925,Z925⟩,⟨(R (R Z1760 u97 97) u102 102),Z7068,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u121 Z2932 121),(R (R Z7701 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4753 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),(R Z5634 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1851,(R (R Z7106 u21 21) u85 85),Z1851,Z1851⟩,⟨(R u121 Z2979 121),(R (R Z7755 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4843 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1195 u85 85),Z6743,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2257 108),Z7360,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3280⟩,⟨⟨(R u10 Z676 10),Z5095,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1430 91),(R (R Z6859 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2439,(R (R Z7500 u21 21) u85 85),Z2439,Z2439⟩,Z3489⟩,⟨⟨Z787,(R Z5307 u56 56),Z787,Z787⟩,⟨(R u91 Z1591 91),(R (R Z6969 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2753,(R (R Z7618 u21 21) u85 85),Z2753,Z2753⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4770 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,Z5678,Z1021,Z1021⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7159 u52 52) u116 116),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z3138 121),Z7784,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4870 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1229,Z6781,Z1229,Z1229⟩,⟨(R u108 Z2274 108),Z7395,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3315⟩,⟨⟨Z695,Z5131,Z695,Z695⟩,⟨Z1503,Z6885,Z1503,Z1503⟩,⟨(R u108 Z2474 108),Z7530,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3589⟩,⟨⟨Z822,(R Z5414 u56 56),Z822,Z822⟩,⟨Z1634,(R (R Z6997 u52 52) u116 116),Z1634,Z1634⟩,⟨(R (R Z2803 u102 102) u117 117),Z7643,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4793 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,(R Z5803 u56 56),Z1110,Z1110⟩,⟨(R u121 Z2093 121),Z7312,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3194,(R (R Z7814 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4891 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1329 u25 25),Z6804,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2350 u38 38),Z7428,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3376⟩,⟨⟨Z724,(R Z5168 u56 56),Z724,Z724⟩,⟨Z1526,Z6927,Z1526,Z1526⟩,⟨(R u121 Z2529 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3641⟩,⟨⟨Z898,Z5474,Z898,Z898⟩,⟨Z1656,Z7029,Z1656,Z1656⟩,⟨Z2900,Z7676,Z2900,Z2900⟩,Z3835⟩⟩,⟨⟨⟨Z187,(R (R Z4815 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1142 u85 85),(R (R Z6718 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2168 u74 74),Z7334,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3247⟩,⟨⟨Z618,(R Z5069 u56 56),Z618,Z618⟩,⟨(R u27 Z1395 27),Z6827,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z7467,Z2388,Z2388⟩,Z3434⟩,⟨⟨Z755,Z5191,Z755,Z755⟩,⟨Z1550,Z6949,Z1550,Z1550⟩,⟨(R Z2590 u116 116),(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3692⟩,⟨⟨Z930,(R Z5538 u56 56),Z930,Z930⟩,⟨Z1765,(R (R Z7082 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u121 Z2942 121),Z7720,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4758 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z5648 u56 56),Z985,Z985⟩,⟨(R u108 Z1859 108),Z7116,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7759 u52 52) u116 116),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z300,(R (R Z4848 u8 8) u72 72),Z300,Z300⟩,⟨Z1199,Z6765,Z1199,Z1199⟩,⟨(R u108 Z2261 108),Z7372,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3294⟩,⟨⟨Z680,Z5100,Z680,Z680⟩,⟨(R Z1470 u25 25),(R (R Z6870 u52 52) u116 116),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2449,Z7507,Z2449,Z2449⟩,Z3509⟩,⟨⟨(R Z798 u8 8),Z5333,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1598 91),Z6976,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7622 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4777 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z5703 u56 56),Z1032,Z1032⟩,⟨Z2011,(R (R Z7163 u52 52) u116 116),Z2011,Z2011⟩,⟨Z3167,Z7789,Z3167,Z3167⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4876 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1236,Z6787,Z1236,Z1236⟩,⟨(R u37 Z2284 37),Z7410,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3322⟩,⟨⟨Z705,Z5136,Z705,Z705⟩,⟨Z1507,Z6889,Z1507,Z1507⟩,⟨(R u108 Z2478 108),Z7544,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3599⟩,⟨⟨(R Z827 u72 72),Z5431,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1641,(R (R Z7005 u52 52) u116 116),Z1641,Z1641⟩,⟨Z2821,(R (R Z7648 u52 52) u116 116),Z2821,Z2821⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4800 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z5813 u56 56),Z1114,Z1114⟩,⟨Z2117,Z7318,Z2117,Z2117⟩,⟨Z3201,(R (R Z7837 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z565,(R (R (R Z4899 u8 8) u56 56) u72 72),Z565,Z565⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6809 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2355 u38 38),Z7441,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3384⟩,⟨⟨Z732,(R Z5174 u56 56),Z732,Z732⟩,⟨Z1535,(R (R Z6933 u21 21) u85 85),Z1535,Z1535⟩,⟨Z2558,(R (R Z7573 u21 21) u85 85),Z2558,Z2558⟩,Z3649⟩,⟨⟨Z909,(R Z5490 u56 56),Z909,Z909⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7033 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2907 u116 116),(R (R Z7683 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨Z191,(R (R Z4823 u8 8) u72 72),Z191,Z191⟩,⟨Z1147,Z6726,Z1147,Z1147⟩,⟨(R (R Z2194 u44 44) u59 59),Z7340,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R Z3260 u123 123)⟩,⟨⟨Z645,Z5073,Z645,Z645⟩,⟨(R u27 Z1402 27),Z6837,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2395,(R (R Z7484 u52 52) u116 116),Z2395,Z2395⟩,Z3446⟩,⟨⟨Z761,Z5206,Z761,Z761⟩,⟨(R u27 Z1560 27),Z6954,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2613,(R (R Z7599 u21 21) u85 85),Z2613,Z2613⟩,Z3708⟩,⟨⟨Z934,(R Z5583 u56 56),Z934,Z934⟩,⟨(R u103 Z1808 103),Z7090,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 Z2948 57),(R (R Z7728 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4762 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z5656,Z1000,Z1000⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7132,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u108 Z3090 108),(R (R Z7764 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4857 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1203,Z6769,Z1203,Z1203⟩,⟨(R u108 Z2265 108),(R (R Z7384 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3301⟩,⟨⟨(R u10 Z684 10),Z5113,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6874 u52 52) u116 116),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2458 u44 44),(R (R Z7518 u52 52) u116 116),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3546⟩,⟨⟨(R Z802 u8 8),Z5366,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1620,Z6982,Z1620,Z1620⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7626 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4782 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1039 u116 116),Z5736,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z7168 u52 52) u116 116),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z3175,(R (R Z7793 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4882 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1248 u72 72),(R (R Z6793 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2294 37),(R (R Z7414 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3351⟩,⟨⟨Z712,(R Z5153 u56 56),Z712,Z712⟩,⟨Z1511,(R (R Z6897 u52 52) u116 116),Z1511,Z1511⟩,⟨Z2485,Z7555,Z2485,Z2485⟩,Z3616⟩,⟨⟨(R u65 Z859 65),Z5442,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1648,(R (R Z7012 u52 52) u116 116),Z1648,Z1648⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7656 u52 52) u116 116),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3817⟩⟩,⟨⟨⟨Z161,(R (R Z4804 u8 8) u72 72),Z161,Z161⟩,⟨Z1134,(R Z5847 u56 56),Z1134,Z1134⟩,⟨(R u10 Z2135 10),(R (R Z7323 u21 21) u85 85),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨Z3207,(R (R Z7843 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z596,Z4979,Z596,Z596⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7449 u52 52) u116 116),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3390⟩,⟨⟨Z739,(R Z5179 u56 56),Z739,Z739⟩,⟨Z1540,Z6941,Z1540,Z1540⟩,⟨Z2573,(R (R Z7579 u21 21) u85 85),Z2573,Z2573⟩,Z3661⟩,⟨⟨Z921,(R Z5495 u56 56),Z921,Z921⟩,⟨(R Z1734 u38 38),(R (R Z7055 u21 21) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2924 57),Z7692,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4828 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,Z6730,Z1158,Z1158⟩,⟨(R u108 Z2203 108),(R (R Z7349 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3265⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5081,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),Z6847,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2406 u39 39),(R (R Z7491 u21 21) u85 85),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3463⟩,⟨⟨Z773,Z5245,Z773,Z773⟩,⟨(R u27 Z1570 27),(R (R Z6960 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7603 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3721⟩,⟨⟨(R u27 Z941 27),Z5591,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1822,(R (R Z7097 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u57 Z2952 57),Z7739,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R (R Z4035 u8 8) u56 56) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4749 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5603,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2975 121),Z7746,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4839 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1182,Z6738,Z1182,Z1182⟩,⟨(R u108 Z2253 108),Z7357,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3274⟩,⟨⟨Z673,Z5091,Z673,Z673⟩,⟨(R u91 Z1427 91),Z6855,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z2435,Z2435⟩,Z3475⟩,⟨⟨Z778,Z5282,Z778,Z778⟩,⟨(R u91 Z1585 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2712 37),(R (R Z7609 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4767 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u52 52),Z5670,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7141 u52 52) u116 116),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u57 Z3117 57),Z7773,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4866 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6777,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),(R (R Z7392 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3311⟩,⟨⟨(R u10 Z689 10),Z5127,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1500,(R (R Z6880 u52 52) u116 116),Z1500,Z1500⟩,⟨(R u108 Z2468 108),Z7526,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3575⟩,⟨⟨Z813,Z5401,Z813,Z813⟩,⟨Z1627,Z6993,Z1627,Z1627⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7632 u21 21) u85 85),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4789 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R Z5749 u56 56),Z1107,Z1107⟩,⟨(R u57 Z2067 57),Z7308,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3183,(R (R Z7808 u52 52) u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4887 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),Z6800,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2342,(R (R Z7421 u21 21) u85 85),Z2342,Z2342⟩,Z3372⟩,⟨⟨(R Z720 u74 74),Z5162,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1516,Z6923,Z1516,Z1516⟩,⟨(R u57 Z2503 57),(R (R Z7562 u52 52) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3635⟩,⟨⟨Z887,(R Z5460 u56 56),Z887,Z887⟩,⟨Z1653,Z7025,Z1653,Z1653⟩,⟨Z2894,Z7665,Z2894,Z2894⟩,Z3825⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4810 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1139,(R Z5871 u56 56),Z1139,Z1139⟩,⟨(R u108 Z2154 108),(R (R Z7329 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z3233 u59 59),(R (R Z7850 u52 52) u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u108 Z610 108),Z5065,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1388 91),Z6821,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z7463,Z2382,Z2382⟩,Z3418⟩,⟨⟨Z752,(R Z5188 u56 56),Z752,Z752⟩,⟨Z1547,(R (R Z6946 u21 21) u85 85),Z1547,Z1547⟩,⟨Z2586,(R (R Z7589 u21 21) u85 85),Z2586,Z2586⟩,Z3689⟩,⟨⟨Z926,Z5510,Z926,Z926⟩,⟨(R (R Z1761 u97 97) u102 102),Z7072,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u121 Z2933 121),Z7703,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4754 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z977 91),Z5636,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1853 108),Z7108,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2980 121),Z7756,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4845 u8 8) u56 56) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1196 u85 85),(R (R Z6744 u52 52) u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2258 108),Z7361,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3283⟩,⟨⟨(R u10 Z677 10),Z5096,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1447,Z6860,Z1447,Z1447⟩,⟨Z2443,Z7502,Z2443,Z2443⟩,Z3491⟩,⟨⟨Z789,(R Z5308 u56 56),Z789,Z789⟩,⟨(R u91 Z1592 91),(R (R Z6970 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2760,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),Z2760,Z2760⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4772 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1026,Z5685,Z1026,Z1026⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7160,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z3144 121),Z7786,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z463 10),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1231,Z6782,Z1231,Z1231⟩,⟨(R u108 Z2275 108),(R (R Z7398 u21 21) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3316⟩,⟨⟨Z699,Z5132,Z699,Z699⟩,⟨Z1504,Z6886,Z1504,Z1504⟩,⟨Z2475,Z7533,Z2475,Z2475⟩,Z3591⟩,⟨⟨(R Z824 u72 72),Z5415,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1635,Z6998,Z1635,Z1635⟩,⟨(R (R Z2804 u102 102) u117 117),Z7644,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z5805,Z1111,Z1111⟩,⟨(R u121 Z2100 121),Z7314,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3198,(R (R Z7833 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4892 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1344,(R (R Z6806 u21 21) u85 85),Z1344,Z1344⟩,⟨(R Z2351 u38 38),Z7429,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3378⟩,⟨⟨Z726,Z5169,Z726,Z726⟩,⟨Z1527,(R (R Z6928 u52 52) u116 116),Z1527,Z1527⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7569 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3642⟩,⟨⟨Z905,Z5479,Z905,Z905⟩,⟨Z1657,Z7030,Z1657,Z1657⟩,⟨Z2901,(R (R Z7678 u52 52) u116 116),Z2901,Z2901⟩,Z3839⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4818 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1143 u85 85),Z6719,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2170,Z7335,Z2170,Z2170⟩,Z3257⟩,⟨⟨Z621,Z5070,Z621,Z621⟩,⟨(R u27 Z1396 27),Z6829,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R (R Z7475 u52 52) u116 116),Z2389,Z2389⟩,Z3436⟩,⟨⟨Z757,Z5192,Z757,Z757⟩,⟨Z1552,Z6950,Z1552,Z1552⟩,⟨(R Z2591 u116 116),(R (R Z7594 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3694⟩,⟨⟨Z931,Z5540,Z931,Z931⟩,⟨Z1773,Z7084,Z1773,Z1773⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7721,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4759 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5649 u56 56),Z989,Z989⟩,⟨(R u108 Z1862 108),Z7118,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7761,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4849 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1200 u85 85),(R (R Z6766 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2262 108),(R (R Z7373 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3295⟩,⟨⟨Z681,Z5103,Z681,Z681⟩,⟨(R (R Z1472 u21 21) u25 25),Z6871,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2450,Z7510,Z2450,Z2450⟩,Z3510⟩,⟨⟨(R Z799 u8 8),(R Z5348 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z6977,Z1606,Z1606⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4778 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,(R Z5704 u56 56),Z1036,Z1036⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z7165,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨Z3172,Z7790,Z3172,Z3172⟩⟩,⟨⟨(R u10 Z480 10),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1240,(R (R Z6789 u52 52) u116 116),Z1240,Z1240⟩,⟨(R u37 Z2285 37),(R (R Z7411 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3327⟩,⟨⟨Z706,Z5137,Z706,Z706⟩,⟨Z1508,Z6890,Z1508,Z1508⟩,⟨(R u108 Z2479 108),Z7552,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3604⟩,⟨⟨(R Z828 u72 72),Z5432,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1642,Z7006,Z1642,Z1642⟩,⟨Z2824,Z7650,Z2824,Z2824⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4801 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z5814,Z1115,Z1115⟩,⟨Z2122,(R (R Z7320 u21 21) u85 85),Z2122,Z2122⟩,⟨Z3203,(R (R Z7838 u52 52) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6810 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2367,Z7442,Z2367,Z2367⟩,Z3385⟩,⟨⟨Z733,Z5175,Z733,Z733⟩,⟨Z1537,Z6934,Z1537,Z1537⟩,⟨Z2560,(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),Z2560,Z2560⟩,Z3651⟩,⟨⟨Z910,Z5492,Z910,Z910⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7035,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2908 u116 116),(R (R Z7684 u52 52) u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4825 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1148,(R (R Z6727 u52 52) u116 116),Z1148,Z1148⟩,⟨(R (R Z2195 u44 44) u59 59),Z7341,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R Z3262 u123 123)⟩,⟨⟨Z647,Z5074,Z647,Z647⟩,⟨(R u27 Z1403 27),Z6843,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2398,(R (R Z7485 u52 52) u116 116),Z2398,Z2398⟩,Z3449⟩,⟨⟨Z764,Z5214,Z764,Z764⟩,⟨(R u27 Z1564 27),Z6957,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7600 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3716⟩,⟨⟨Z935,Z5587,Z935,Z935⟩,⟨(R Z1815 u97 97),Z7092,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u57 Z2949 57),(R (R Z7729 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4763 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1001,Z5658,Z1001,Z1001⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7133 u52 52) u116 116),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u108 Z3097 108),(R (R Z7765 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4861 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1206,Z6771,Z1206,Z1206⟩,⟨(R u108 Z2266 108),Z7387,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3303⟩,⟨⟨Z685,Z5114,Z685,Z685⟩,⟨(R (R Z1495 u85 85) u89 89),Z6876,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2462 108),Z7520,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3550⟩,⟨⟨(R Z803 u8 8),Z5370,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1621,Z6983,Z1621,Z1621⟩,⟨Z2790,(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),Z2790,Z2790⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4783 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u116 116),Z5737,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z7169 u52 52) u116 116),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z3177,Z7796,Z3177,Z3177⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4883 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1249,Z6794,Z1249,Z1249⟩,⟨Z2329,(R (R Z7415 u21 21) u85 85),Z2329,Z2329⟩,Z3352⟩,⟨⟨Z713,Z5155,Z713,Z713⟩,⟨Z1512,Z6899,Z1512,Z1512⟩,⟨(R u57 Z2490 57),Z7556,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3619⟩,⟨⟨(R u65 Z866 65),Z5443,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,Z7015,Z1649,Z1649⟩,⟨(R (R Z2831 u39 39) u56 56),Z7658,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4805 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1135,(R Z5849 u56 56),Z1135,Z1135⟩,⟨(R u10 Z2137 10),(R (R Z7324 u21 21) u85 85),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨Z3208,(R (R Z7844 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u108 Z598 108),Z5000,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2377 u102 102) u109 109),Z7450,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3412⟩,⟨⟨Z742,Z5180,Z742,Z742⟩,⟨Z1542,(R (R Z6942 u52 52) u116 116),Z1542,Z1542⟩,⟨Z2574,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z2574,Z2574⟩,Z3663⟩,⟨⟨Z922,Z5498,Z922,Z922⟩,⟨(R Z1735 u38 38),Z7062,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2926 57),(R (R Z7693 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4832 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,Z6732,Z1167,Z1167⟩,⟨Z2207,Z7351,Z2207,Z2207⟩,Z3267⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5084 u56 56),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1423 91),Z6848,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2407 u39 39),(R (R Z7492 u21 21) u85 85),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3469⟩,⟨⟨Z774,Z5261,Z774,Z774⟩,⟨(R u27 Z1571 27),(R (R Z6961 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7604 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3722⟩,⟨⟨(R u27 Z945 27),Z5593,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1825,(R (R Z7098 u21 21) u85 85),Z1825,Z1825⟩,⟨(R u57 Z2953 57),Z7740,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4751 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),(R Z5604 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1848,(R (R Z7104 u21 21) u85 85),Z1848,Z1848⟩,⟨(R u121 Z2976 121),Z7747,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4840 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1183,Z6739,Z1183,Z1183⟩,⟨(R u108 Z2254 108),(R (R Z7358 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3276⟩,⟨⟨Z674,Z5092,Z674,Z674⟩,⟨(R u91 Z1428 91),Z6857,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,(R (R Z7498 u21 21) u85 85),Z2437,Z2437⟩,Z3483⟩,⟨⟨Z783,Z5283,Z783,Z783⟩,⟨(R u91 Z1586 91),(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2714 37),(R (R Z7610 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4768 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,(R Z5676 u56 56),Z1016,Z1016⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7146,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u57 Z3118 57),Z7782,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4867 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6778,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),(R (R Z7393 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3312⟩,⟨⟨(R u10 Z690 10),Z5128,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1501,Z6882,Z1501,Z1501⟩,⟨(R u108 Z2472 108),(R (R Z7527 u52 52) u116 116),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3577⟩,⟨⟨Z815,Z5402,Z815,Z815⟩,⟨Z1629,Z6995,Z1629,Z1629⟩,⟨(R Z2801 u117 117),Z7633,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4791 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,Z5752,Z1108,Z1108⟩,⟨(R u57 Z2076 57),Z7309,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3186,(R (R Z7812 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4888 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,Z6801,Z1307,Z1307⟩,⟨Z2345,Z7424,Z2345,Z2345⟩,Z3373⟩,⟨⟨(R Z722 u74 74),Z5163,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1517,Z6924,Z1517,Z1517⟩,⟨(R u121 Z2516 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3637⟩,⟨⟨Z894,Z5462,Z894,Z894⟩,⟨Z1654,Z7026,Z1654,Z1654⟩,⟨Z2895,Z7673,Z2895,Z2895⟩,Z3830⟩⟩,⟨⟨⟨Z175,(R (R Z4811 u8 8) u72 72),Z175,Z175⟩,⟨Z1140,Z6713,Z1140,Z1140⟩,⟨(R u108 Z2155 108),(R (R Z7330 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3234 u59 59),(R (R Z7851 u52 52) u116 116),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u108 Z611 108),Z5066,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1390 91),Z6823,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2385,(R (R Z7464 u52 52) u116 116),Z2385,Z2385⟩,Z3420⟩,⟨⟨Z753,(R Z5189 u56 56),Z753,Z753⟩,⟨Z1548,Z6947,Z1548,Z1548⟩,⟨Z2587,(R (R Z7591 u21 21) u85 85),Z2587,Z2587⟩,Z3690⟩,⟨⟨Z927,Z5521,Z927,Z927⟩,⟨(R Z1762 u97 97),Z7076,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u121 Z2939 121),(R (R Z7708 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4755 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z979 91),(R Z5639 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1855 108),(R (R Z7114 u52 52) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2981 121),Z7757,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4846 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1197 u85 85),Z6745,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2259 108),Z7362,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u10 Z678 10),(R Z5098 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1468 u21 21) u25 25),Z6861,(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨Z2444,Z7503,Z2444,Z2444⟩,Z3495⟩,⟨⟨Z793,Z5321,Z793,Z793⟩,⟨(R u91 Z1596 91),Z6972,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2762,(R (R Z7620 u21 21) u85 85),Z2762,Z2762⟩,Z3752⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4773 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1027,Z5700,Z1027,Z1027⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7161,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R Z7787 u52 52) u116 116),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4873 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1232,Z6783,Z1232,Z1232⟩,⟨(R u37 Z2278 37),Z7401,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3317⟩,⟨⟨Z700,(R Z5134 u56 56),Z700,Z700⟩,⟨Z1505,Z6887,Z1505,Z1505⟩,⟨Z2476,(R (R Z7535 u52 52) u116 116),Z2476,Z2476⟩,Z3593⟩,⟨⟨(R Z825 u72 72),Z5416,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1636,Z7003,Z1636,Z1636⟩,⟨Z2806,Z7646,Z2806,Z2806⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4797 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,(R Z5811 u56 56),Z1112,Z1112⟩,⟨(R u121 Z2106 121),Z7315,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3199,Z7835,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6807 u21 21) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2353 u38 38),(R (R Z7430 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3380⟩,⟨⟨Z728,Z5171,Z728,Z728⟩,⟨Z1528,Z6929,Z1528,Z1528⟩,⟨Z2541,(R (R Z7570 u21 21) u85 85),Z2541,Z2541⟩,Z3644⟩,⟨⟨Z906,Z5481,Z906,Z906⟩,⟨Z1658,(R (R Z7031 u52 52) u116 116),Z1658,Z1658⟩,⟨Z2905,Z7680,Z2905,Z2905⟩,Z3854⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4819 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1144 u85 85),Z6722,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2181,Z7337,Z2181,Z2181⟩,(R Z3258 u123 123)⟩,⟨⟨Z640,Z5071,Z640,Z640⟩,⟨(R u27 Z1399 27),Z6833,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R (R Z7479 u52 52) u116 116),Z2392,Z2392⟩,Z3441⟩,⟨⟨Z758,Z5199,Z758,Z758⟩,⟨Z1553,Z6951,Z1553,Z1553⟩,⟨(R Z2593 u116 116),(R (R Z7595 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3696⟩,⟨⟨Z932,(R Z5568 u56 56),Z932,Z932⟩,⟨(R Z1787 u39 39),Z7085,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2946,(R (R Z7723 u52 52) u116 116),Z2946,Z2946⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4760 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z5652,Z990,Z990⟩,⟨(R Z1867 u116 116),(R (R Z7124 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7762,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4852 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1201,Z6767,Z1201,Z1201⟩,⟨(R u108 Z2263 108),Z7375,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3299⟩,⟨⟨(R u10 Z682 10),(R Z5111 u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1476,Z6872,Z1476,Z1476⟩,⟨Z2451,Z7512,Z2451,Z2451⟩,Z3512⟩,⟨⟨Z800,Z5354,Z800,Z800⟩,⟨Z1614,(R (R Z6978 u52 52) u116 116),Z1614,Z1614⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7624 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u116 116),(R Z5728 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7166,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z3173,(R (R Z7791 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4880 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1242,Z6791,Z1242,Z1242⟩,⟨(R u37 Z2290 37),(R (R Z7412 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3339⟩,⟨⟨Z707,Z5148,Z707,Z707⟩,⟨Z1509,Z6895,Z1509,Z1509⟩,⟨(R u108 Z2480 108),(R (R Z7553 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3613⟩,⟨⟨(R Z829 u72 72),Z5436,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1646,Z7008,Z1646,Z1646⟩,⟨(R (R Z2827 u39 39) u56 56),Z7654,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4802 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,Z5816,Z1132,Z1132⟩,⟨(R u10 Z2126 10),(R (R Z7321 u21 21) u85 85),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z3204,(R (R Z7839 u52 52) u116 116),Z3204,Z3204⟩⟩,⟨⟨(R u10 Z579 10),(R (R Z4901 u8 8) u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6812 u21 21) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2371,Z7444,Z2371,Z2371⟩,Z3386⟩,⟨⟨Z735,Z5176,Z735,Z735⟩,⟨Z1538,Z6936,Z1538,Z1538⟩,⟨(R Z2563 u52 52),(R (R Z7575 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3652⟩,⟨⟨Z911,Z5493,Z911,Z911⟩,⟨Z1712,Z7036,Z1712,Z1712⟩,⟨Z2909,Z7688,Z2909,Z2909⟩,Z3861⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4826 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,Z6728,Z1154,Z1154⟩,⟨(R u108 Z2197 108),Z7343,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z665 u69 69),Z5076,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1404 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,(R (R Z7489 u21 21) u85 85),Z2401,Z2401⟩,Z3452⟩,⟨⟨Z771,Z5215,Z771,Z771⟩,⟨(R u27 Z1565 27),Z6958,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3718⟩,⟨⟨Z936,Z5588,Z936,Z936⟩,⟨Z1818,(R (R Z7095 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u57 Z2950 57),Z7735,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4764 u8 8) u56 56) u72 72),Z35,Z35⟩,⟨Z1003,(R Z5659 u56 56),Z1003,Z1003⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7134,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7768,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4862 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1212,Z6773,Z1212,Z1212⟩,⟨(R u108 Z2267 108),(R (R Z7388 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3305⟩,⟨⟨Z686,Z5115,Z686,Z686⟩,⟨(R Z1496 u89 89),Z6877,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2465,Z7522,Z2465,Z2465⟩,Z3564⟩,⟨⟨Z806,Z5372,Z806,Z806⟩,⟨Z1622,(R (R Z6988 u52 52) u116 116),Z1622,Z1622⟩,⟨Z2792,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),Z2792,Z2792⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4784 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u116 116),Z5745,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2054,Z7301,Z2054,Z2054⟩,⟨Z3178,(R (R Z7804 u52 52) u116 116),Z3178,Z3178⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4884 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1250 u72 72),Z6795,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2332,(R (R Z7417 u21 21) u85 85),Z2332,Z2332⟩,Z3353⟩,⟨⟨Z717,Z5158,Z717,Z717⟩,⟨Z1513,Z6917,Z1513,Z1513⟩,⟨(R u57 Z2493 57),(R (R Z7557 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3620⟩,⟨⟨Z883,Z5452,Z883,Z883⟩,⟨Z1650,Z7022,Z1650,Z1650⟩,⟨(R Z2854 u117 117),Z7661,(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3820⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4806 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1136,(R Z5859 u56 56),Z1136,Z1136⟩,⟨(R Z2138 u44 44),(R (R Z7326 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3209,(R (R Z7845 u52 52) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z600 108),(R Z5038 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2378 u109 109),Z7451,(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3413⟩,⟨⟨Z744,Z5181,Z744,Z744⟩,⟨Z1543,Z6943,Z1543,Z1543⟩,⟨Z2577,(R (R Z7585 u21 21) u85 85),Z2577,Z2577⟩,Z3666⟩,⟨⟨Z923,(R Z5503 u56 56),Z923,Z923⟩,⟨(R Z1737 u38 38),(R (R Z7064 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7695,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,Z3866⟩⟩,⟨⟨⟨Z247,(R (R (R Z4834 u8 8) u56 56) u72 72),Z247,Z247⟩,⟨Z1168,Z6733,Z1168,Z1168⟩,⟨(R Z2222 u123 123),Z7353,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3268⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5086,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1424 91),Z6850,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u103 Z2416 103),(R (R Z7493 u21 21) u85 85),(R u103 Z2416 103),(R u103 Z2416 103)⟩,Z3470⟩,⟨⟨Z775,(R Z5264 u56 56),Z775,Z775⟩,⟨(R u27 Z1572 27),(R (R Z6962 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2703 37),(R (R Z7606 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3724⟩,⟨⟨(R u27 Z951 27),(R Z5594 u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1831,(R (R Z7099 u21 21) u85 85),Z1831,Z1831⟩,⟨(R u57 Z2954 57),Z7742,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4737 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27409 ok27409)
