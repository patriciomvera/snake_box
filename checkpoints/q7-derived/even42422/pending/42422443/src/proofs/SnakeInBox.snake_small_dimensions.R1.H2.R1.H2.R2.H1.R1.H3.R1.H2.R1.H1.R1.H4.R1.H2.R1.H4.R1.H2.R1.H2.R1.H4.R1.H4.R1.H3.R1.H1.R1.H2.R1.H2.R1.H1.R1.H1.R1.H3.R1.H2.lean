import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229558448218118) (lf 8412679177889687191624) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108608413863) (lf 765699902952259616) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11745353871) (lf 3195197) (lf 11745353871) (lf 11745353871)) (node (lf 32438747504683) (lf 7379481339386699038744) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726248130400632852) (lf 2023504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250155) (lf 1062942977796210730) (lf 16846250155) (lf 16846250155))) (node (node (lf 48930482233353) (lf 3473785) (lf 48930482233353) (lf 48930482233353)) (node (lf 11879702697) (lf 8265042151815214858270) (lf 11879702697) (lf 11879702697)) (node (lf 123709622493385) (lf 8707863076682223829000) (lf 123709622493385) (lf 123709622493385)) (node (lf 16175145137) (lf 8191345269503022563398) (lf 16175145137) (lf 16175145137))) (node (node (lf 52229017165851) (lf 878307491728326696) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 864790088797028396) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 792714903646765076) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8523833403))) (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 1135023667417153620) (lf 3154452519) (lf 3154452519)) (node (lf 57729259986953) (lf 9150593984532266614870) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 1044923081460154400) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (node (lf 59926403964965) (lf 6862945485923151052828) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232641470535) (lf 108863664291910) (lf 52232641470535) (lf 52232641470535)) (node (lf 1957999) (lf 8117459201921619902512) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007049) (lf 107212584615960) (lf 119309428007049) (lf 119309428007049)) (node (lf 1482805) (lf 7379481348182792060968) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 7305649321597894688782) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 8560289168072744091736) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140077751713934) (lf 116561319460908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389091373) (lf 1144024264971190316) (lf 8389091373) (lf 8389091373)) (node (lf 123710025212065) (lf 1044916484390387732) (lf 123710025212065) (lf 123710025212065)) (lf 139105067180253))) (node (node (node (lf 10134560903) (lf 3277089) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 1080989267981631588) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557845983368) (lf 98415820800014) (lf 127557845983368) (lf 127557845983368)) (node (lf 136904835916005) (lf 11006509092) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190675) (lf 3211615) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221931) (lf 8855301932278463594524) (lf 131403519221931) (lf 131403519221931)) (node (lf 1777753) (lf 90169080578056) (lf 1777753) (lf 1777753)) (node (lf 131407411994799) (lf 13288210502) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073901723) (lf 878297595318222876) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515687) (lf 7896161319033439420456) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 122055320911886) (lf 139103053766869) (lf 139103053766869)) (lf 16712114357)) (node (node (lf 106113677910173) (lf 1035935128356700206) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 7379562416274619760686) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 765696604417376282) (lf 1876069) (lf 1876069)) (lf 140204578824415))) (node (node (node (lf 11342520455) (lf 3309867) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402121) (lf 6641530511643681980440) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714383) (lf 135800424103968) (lf 16040714383) (lf 16040714383)) (node (lf 132506789159081) (lf 8707655929791062081578) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5838725143) (lf 3162479) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 1026907583170314270) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 118756383326216) (lf 66526426865689) (lf 66526426865689)) (node (lf 62129722695761) (lf 129756868477016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6241361941) (lf 878300893987373086) (lf 6241361941) (lf 6241361941)) (node (lf 4362543145) (lf 9371972902526925963304) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 693635711844433940) (lf 69825364418591) (lf 69825364418591)) (lf 13872496543863466164312)) (node (node (lf 2885984291) (lf 900827140340645946) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 9298276001523035996206) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 8191246166121964421146) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 16980517057)))) (node (node (node (node (lf 286727) (lf 3227913) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 1026930679290298440) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044231) (lf 8486529204579442917448) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407143297191) (lf 108862389141536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171593) (lf 3440961) (lf 1171593) (lf 1171593)) (node (lf 1342104577746755618) (lf 8264979098121896673304) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 119311307530389) (lf 14765416540) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722662957) (lf 8707854088174666743850) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953460905) (lf 9150611968144450551838) (lf 12953460905) (lf 12953460905)) (node (lf 119311307448473) (lf 5903624714399380570126) (lf 119311307448473) (lf 119311307448473)) (node (lf 1007715) (lf 8560289158177139441734) (lf 1007715) (lf 1007715))) (node (node (lf 122606352326811) (lf 1008913530189774888) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001260044443) (lf 1080962874132037676) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332690051153) (lf 9932767252) (lf 53332690051153) (lf 53332690051153)) (lf 16980598971))) (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 11342766243) (lf 1035945575126450262) (lf 11342766243) (lf 11342766243)) (node (lf 57730333745161) (lf 9150621013826612281444) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 8191345248612301635616) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 900805692213264412) (lf 7315267629) (lf 7315267629)) (node (lf 122610110882003) (lf 129754385449040) (lf 122610110882003) (lf 122610110882003)) (node (lf 69826438291503) (lf 990888681219424304) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7969822186296669536392) (lf 900827138058944536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93091568007182266614972436) (lf 8412553059507934543912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070931) (lf 8117333082440355627022) (lf 14967070931) (lf 14967070931)) (lf 2007157)) (node (node (lf 53328528793625) (lf 126456924258348) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362444829) (lf 1080981565829988396) (lf 4362444829) (lf 4362444829)) (node (lf 15101305049) (lf 8781641052375011262484) (lf 15101305049) (lf 15101305049)) (lf 139104664527069))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 1117019164512288870) (lf 57728186064937) (lf 57728186064937)) (node (lf 1794243) (lf 990890334245060628) (lf 1794243) (lf 1794243)) (node (lf 132506789404873) (lf 127554355527716) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516071190661) (lf 3318163) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403384971431) (lf 9298185919634883772444) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106603545) (lf 765686708812726280) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372026984762366017710) (lf 127556637229126) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981886983818403986) (lf 900827138327379996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466535) (lf 8265105207707556298792) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 891790796914212878) (lf 123709890928797) (lf 123709890928797)) (lf 16443547861)) (node (node (lf 12953329823) (lf 1144021519413788718) (lf 12953329823) (lf 12953329823)) (node (lf 8523341871) (lf 8265042160611307880494) (lf 8523341871) (lf 8523341871)) (node (lf 13134568226422340206628) (lf 792718202181648410) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 17114833121))) (node (node (node (lf 13490266249) (lf 3211569) (lf 13490266249) (lf 13490266249)) (node (lf 101716168319113) (lf 8412417942723020161048) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 135800692539428) (lf 5839167571) (lf 5839167571)) (node (lf 8855486620552901755048) (lf 120957688315946) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546515) (lf 3309935) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 6862972508620426952734) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426767385) (lf 129751499767816) (lf 66526426767385) (lf 66526426767385)) (node (lf 13577312605488510992432) (lf 129757136912476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10537361557) (lf 954870333990141982) (lf 10537361557) (lf 10537361557)) (node (lf 8120639513) (lf 9298275998224501112872) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 720657309608706068) (lf 123710025195735) (lf 123710025195735)) (lf 13872496543862660726840)) (node (node (lf 15235063971) (lf 1035935129162006586) (lf 15235063971) (lf 15235063971)) (node (lf 12953575601) (lf 8412616119798322495546) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616163) (lf 999883785980477466) (lf 61029942616163) (lf 61029942616163)) (lf 16711950529)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 1135017070347386952) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 9371972920119112007752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 122056528871456) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879440521) (lf 3211591) (lf 11879440521) (lf 11879440521)) (node (lf 128654538793122) (lf 7896161310237346398232) (lf 128654538793122) (lf 128654538793122)) (node (lf 134705007206549) (lf 15570108467) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057873125) (lf 118759067680816) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 119307280507017) (lf 3359103) (lf 119307280507017) (lf 119307280507017)) (node (lf 434227) (lf 837761893560320040) (lf 434227) (lf 434227)) (node (lf 136904298930329) (lf 84671925010446) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023669) (lf 1062968266563715152) (lf 2023669) (lf 2023669))) (node (node (lf 122608365592731) (lf 1116999921246863400) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126002723126591642) (lf 1080969471201902636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 127553281785876) (lf 53332689952801) (lf 53332689952801)) (lf 16846250171))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 119310502125705) (lf 9150666050922397696102) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738633) (lf 96768029491236) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (node (lf 61026184060971) (lf 6862972507520915324956) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441649815) (lf 666607517010395144) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192090855) (lf 1071953475720052784) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10404224882845128286226) (lf 1026927927625547800) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1098979476296319140) (lf 7896107275837910876200) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846119067) (lf 8117360104038119899150) (lf 16846119067) (lf 16846119067)) (lf 8121131061)) (node (node (lf 53330676293661) (lf 139651063988268) (lf 53330676293661) (lf 53330676293661)) (node (lf 8389042205) (lf 1144037459110920236) (lf 8389042205) (lf 8389042205)) (node (lf 1013431976714764448) (lf 8781713109969049321492) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884496544902529086))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 89464347790445215167578120) (lf 1135039060579942512) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 761937) (lf 1112518860668239898) (lf 761937) (lf 761937)) (node (lf 128108608430249) (lf 8191246171619522560036) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 8412471989217083588638) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882121) (lf 96766150443016) (lf 66526426882121) (lf 66526426882121)) (node (lf 9372022478413690945710) (lf 14764703824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214830107) (lf 1035935127148740636) (lf 2214830107) (lf 2214830107)) (node (lf 2023615) (lf 8855446054063609479208) (lf 2023615) (lf 2023615)) (node (lf 1008927827197329564) (lf 1044913185855504398) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1040503)) (node (node (lf 12953329821) (lf 963877534721294388) (lf 12953329821) (lf 12953329821)) (node (lf 12953575583) (lf 9298059828740921819182) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 118757591285786) (lf 128108474425509) (lf 128108474425509)) (lf 17114800321))) (node (node (node (lf 1278084) (lf 3326257) (lf 1278084) (lf 1278084)) (node (lf 128104984289417) (lf 7379454317788934766616) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698602707) (lf 16577331248) (lf 14698602707) (lf 14698602707)) (node (lf 16040960235) (lf 130853293113386) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3482023) (lf 14429642887) (lf 14429642887)) (node (lf 62125695672361) (lf 9297942726354516951070) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043093) (lf 8560181037701221892104) (lf 136903762043093) (lf 136903762043093)) (node (lf 16175194349) (lf 130856782774366) (lf 16175194349) (lf 16175194349))) (node (node (lf 121506840682645) (lf 1035935127282958366) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622837) (lf 900815587817930796) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 93468420816916) (lf 140202833862815) (lf 140202833862815)) (lf 16712016089)) (node (node (lf 8338730055520019054755) (lf 954870336271843392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953460897) (lf 9150611983537613340730) (lf 12953460897) (lf 12953460897)) (node (lf 57731273252903) (lf 8707836064980064206874) (lf 57731273252903) (lf 57731273252903)) (lf 1144052860462039232)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1026937276360065108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 9298276015816687157320) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 891800692518862880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587977) (lf 3457353) (lf 11879587977) (lf 11879587977)) (node (lf 26941055131685) (lf 9150548914451132366872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364884) (lf 16577822828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 131957302051044) (lf 129754184122416) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 119307280490633) (lf 3473791) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482931) (lf 1026913080728453160) (lf 1482931) (lf 1482931)) (node (lf 9150593986187843240088) (lf 720654011073822734) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2007219) (lf 1062971565098647632) (lf 2007219) (lf 2007219))) (node (node (lf 8191075032088930599054) (lf 107214463729708) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362559517) (lf 1026930672914726956) (lf 4362559517) (lf 4362559517)) (node (lf 53332287299617) (lf 8191246162823429537812) (lf 53332287299617) (lf 53332287299617)) (lf 8389501021))) (node (node (node (lf 1105927) (lf 3326235) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 1117015865977405536) (lf 15503515783) (lf 15503515783)) (node (lf 118760746303624) (lf 16577003528) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642281) (lf 8191147092427720228900) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980732527781374738436) (lf 3178845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 61026049810447) (lf 8486313007608072929308) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798002144061571222) (lf 693629114774667272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192058031) (lf 8707863098672456384560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1270046982769172498) (lf 1135014318682636312) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 516119) (lf 8855337967672552390696) (lf 516119) (lf 516119)) (node (lf 53332555767837) (lf 108861181181966) (lf 53332555767837) (lf 53332555767837)) (lf 7852433461)) (node (node (lf 10625756967207516225564) (lf 954870335063883822) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11658900736126495326236) (lf 7379535394676855488558) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 15772475619) (lf 90170288537626) (lf 15772475619) (lf 15772475619)) (lf 17114816703))) (node (node (node (lf 9740205152082650513412) (lf 3162411) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824421) (lf 1144052856904466556) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 16577200160) (lf 16040714439) (lf 16040714439)) (node (lf 136904835899561) (lf 96768432144426) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781442908838841073806) (lf 864777994169057310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769429) (lf 8707655911099364409352) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129856946225) (lf 15972810832) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6241361947) (lf 1144021518205829148) (lf 6241361947) (lf 6241361947)) (node (lf 9076653869361316282518) (lf 8486529186987256873000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 8781641049076476379150) (lf 1826911) (lf 1826911)) (lf 2089207)) (node (node (lf 15101075617) (lf 1116999922052169780) (lf 15101075617) (lf 15101075617)) (node (lf 17114325179) (lf 9150593962542034059310) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 129752707727386) (lf 134705812644005) (lf 134705812644005)) (lf 16980582641))) (node (node (node (lf 148437157003279) (lf 3424567) (lf 148437157003279) (lf 148437157003279)) (node (lf 8560081976655523119240) (lf 864774695634173976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1744981) (lf 13288128563) (lf 1744981) (lf 1744981)) (node (lf 16040943843) (lf 8560181056392919564330) (lf 16040943843) (lf 16040943843))) (node (node (lf 18143619751945) (lf 3375481) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124826914795126824) (lf 7379535385880762466334) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709622509721) (lf 1071931485487497224) (lf 123709622509721) (lf 123709622509721)) (node (lf 16175194289) (lf 972886377069412422) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302559) (lf 107213658357800) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 1080959575597105196) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 8560054943508725055508) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9187586568371679461560)) (node (node (lf 55528894308389) (lf 1035935129564659776) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 8855337980866691924032) (lf 1859779) (lf 1859779)) (node (lf 131407277777123) (lf 8781695098869074690074) (lf 131407277777123) (lf 131407277777123)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1468229559387742214) (lf 9150548940839411433544) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 131407143526599) (lf 96767761055776) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13892837519) (lf 3277117) (lf 13892837519) (lf 13892837519)) (node (lf 10994520702001000833058) (lf 8264925054926368129048) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12544308436063486623764) (lf 14496981080) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224444023324234498218) (lf 1071950177185169450) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 84628054252200188107210772) (lf 3506553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 8412616104405159706654) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930389) (lf 8707908112678497615880) (lf 136904298930389) (lf 136904298930389)) (node (lf 1085498367919587504) (lf 8560280150977884684358) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52229017165839) (lf 900827139132686376) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341787) (lf 900818886352863276) (lf 4228341787) (lf 4228341787)) (node (lf 9371950412022486253726) (lf 7969786154746709934100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17114833147))) (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912548903) (lf 1144030866671910996) (lf 6912548903) (lf 6912548903)) (node (lf 57730333810761) (lf 9150612004428334268512) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243881) (lf 1071944679627030560) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 7379454319987958022172) (lf 7315234859) (lf 7315234859)) (node (lf 52232641372183) (lf 118755242475600) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826572574823) (lf 8191246178216592326704) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6789122479188201341064) (lf 878297595049787416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825639461) (lf 8264925063722461151272) (lf 3825639461) (lf 3825639461)) (node (lf 14832853203) (lf 738668409583337486) (lf 14832853203) (lf 14832853203)) (node (lf 2056371) (lf 8560289170271767347292) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 117660831105068) (lf 1318945) (lf 1318945)) (node (lf 4362510381) (lf 1008922871206674476) (lf 4362510381) (lf 4362510381)) (node (lf 15101321433) (lf 1071938082557263892) (lf 15101321433) (lf 15101321433)) (lf 16980549869))) (node (node (node (lf 11208302727) (lf 3293473) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 1117018065000661092) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695939) (lf 135799216144398) (lf 1695939) (lf 1695939)) (node (lf 128108608659657) (lf 118758262374436) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 99516339626131) (lf 3244383) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458762415) (lf 8265042150715703230492) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287348821) (lf 8117306057544056471560) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203773452495) (lf 118760544075846) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 837756402579759250) (lf 878300893853155356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515671) (lf 8265096200508301541416) (lf 1515671) (lf 1515671)) (node (lf 121510733455517) (lf 127552879132686) (lf 121510733455517) (lf 121510733455517)) (lf 16980549861)) (node (node (lf 10805829785) (lf 1080971124630487086) (lf 10805829785) (lf 10805829785)) (node (lf 8523358271) (lf 8265006131814288850990) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 8191120065332397817882) (lf 59930430971941) (lf 59930430971941)) (lf 9408965512754617893054))) (node (node (node (lf 13490004103) (lf 3326251) (lf 13490004103) (lf 13490004103)) (node (lf 101716705222821) (lf 6862891440528599253016) (lf 101716705222821) (lf 101716705222821)) (node (lf 1071978770998018190) (lf 990890335050367008) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136904835670185) (lf 108863060230186) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893331) (lf 3211631) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 1080950779504066590) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 120955406614536) (lf 66526963769417) (lf 66526963769417)) (node (lf 62129722695729) (lf 130856380121176) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88521223397525) (lf 878304192522305566) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543129) (lf 8855473075661373751336) (lf 4362543129) (lf 4362543129)) (node (lf 1576312652513853470) (lf 8707556838504631844884) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 13872496543863466164280)) (node (node (lf 6644080675) (lf 963877535123947578) (lf 6644080675) (lf 6644080675)) (node (lf 35738356162593) (lf 8855274923874838855732) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 8560181047596826542106) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 16980385985)))) (node (node (node (node (lf 286739) (lf 3260681) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1035937878545055816) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 8855464086054305038408) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266394310) (lf 10738073632) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1319055) (lf 3473729) (lf 1319055) (lf 1319055)) (node (lf 1342104577880973346) (lf 7822320290746845429784) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 134705007239381) (lf 16577691740) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727060930605) (lf 8560289142783976652842) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686377) (lf 9298275992726942973982) (lf 16174686377) (lf 16174686377)) (node (lf 136903762026649) (lf 81373390077966) (lf 136903762026649) (lf 136903762026649)) (node (lf 1007667) (lf 990910671452045392) (lf 1007667) (lf 1007667))) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 855786745484361882) (lf 900822184887795756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690051105) (lf 118757188632596) (lf 53332690051105) (lf 53332690051105)) (lf 17114816747))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 11745435815) (lf 1080981571400237142) (lf 11745435815) (lf 11745435815)) (node (lf 12101532535098123534344) (lf 9150666049822886068324) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642341) (lf 8560280130087163756576) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 3375445) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 1026906483658686492) (lf 7315234853) (lf 7315234853)) (node (lf 119311441748167) (lf 78074452492296) (lf 119311441748167) (lf 119311441748167)) (node (lf 1648386740367253606) (lf 999895880608383024) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 7969822190145161576584) (lf 954870333587488792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 9150422822457658785832) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 96766553096206) (lf 16846151899) (lf 16846151899)) (lf 8389599349)) (node (node (lf 53330676293663) (lf 131954482479148) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389140525) (lf 1144031961552699436) (lf 8389140525) (lf 8389140525)) (node (lf 123709890961569) (lf 8707863083279293595668) (lf 123709890961569) (lf 123709890961569)) (lf 1139548161054703836))) (node (node (node (lf 13355901063) (lf 3227941) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128457) (lf 1135033563021803622) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925315) (lf 12013748250) (lf 1925315) (lf 1925315)) (node (lf 132506789404841) (lf 129753378816036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136316053) (lf 3342687) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015105904783) (lf 756691601769955358) (lf 105015105904783) (lf 105015105904783)) (node (lf 53332287348809) (lf 8117333079141820743688) (lf 53332287348809) (lf 53332287348809)) (node (lf 8855513644349823500462) (lf 129755660517446) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952621714) (lf 954870333855924252) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466519) (lf 8855401018067335692328) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 7969885230639977381902) (lf 139103322218653) (lf 139103322218653)) (lf 16443547829)) (node (node (lf 15100813471) (lf 878304193998700596) (lf 15100813471) (lf 15100813471)) (node (lf 8523341855) (lf 8412616113201252728878) (lf 8523341855) (lf 8523341855)) (node (lf 13134604255219359170596) (lf 8560081968405024210970) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 17114833089))) (node (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 8855139800492854706200) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430150867) (lf 1112510065246175268) (lf 14430150867) (lf 14430150867)) (node (lf 9150634525732254580904) (lf 122057199960106) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429642899) (lf 3342703) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688745) (lf 7379481342685233922078) (lf 62125695688745) (lf 62125695688745)) (node (lf 103972048137830297584074776) (lf 130851011411976) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13577312605488242360368) (lf 130856648556636) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 121506572230805) (lf 963877533244899358) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 9372062974519473537064) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 90169885884436) (lf 140202833862871) (lf 140202833862871)) (lf 16712114409)) (node (node (lf 11476983971) (lf 1135014320964337722) (lf 11476983971) (lf 11476983971)) (node (lf 12953575585) (lf 9150485882748046737466) (lf 12953575585) (lf 12953575585)) (node (lf 57731273482311) (lf 1044919782925271066) (lf 57731273482311) (lf 57731273482311)) (lf 16175079617)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 1144024269602144328) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 8855473093253559795784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 127554087092256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1319049) (lf 3227975) (lf 1319049) (lf 1319049)) (node (lf 128655344124075) (lf 8265096191712208519192) (lf 128655344124075) (lf 128655344124075)) (node (lf 1098999269854716114) (lf 15570722920) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104127639781) (lf 120958090969136) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 483379) (lf 864783491727196200) (lf 483379) (lf 483379)) (node (lf 136903761928345) (lf 693632413309550606) (lf 136903761928345) (lf 136903761928345)) (node (lf 2056437) (lf 1071975465952673872) (lf 2056437) (lf 2056437))) (node (node (lf 122606218043535) (lf 1135014319756378152) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227823600260169882) (lf 954873077803057196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 129752305074196) (lf 53332555800657) (lf 53332555800657)) (lf 16846119099))) (node (node (node (lf 1220741) (lf 3244315) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 1026943873429831776) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147913) (lf 9372081032898448162936) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738601) (lf 7305703376888051138596) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189316623) (lf 8855220867485170778140) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631495) (lf 8117233999950018412552) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192090799) (lf 8560280138883256778800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1270031589472165906) (lf 1035935126880305176) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1098979476296319124) (lf 8265042157312772997160) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 8191147080333092323342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389566565)) (node (node (lf 53330676293657) (lf 878300895061114926) (lf 53330676293657) (lf 53330676293657)) (node (lf 8388976669) (lf 1117018059967332396) (lf 8388976669) (lf 8388976669)) (node (lf 6913040483) (lf 87971265249306) (lf 6913040483) (lf 6913040483)) (lf 14093884496544902398014))) (node (node (node (lf 40134926082057) (lf 3375401) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 1144046259834699888) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 893009) (lf 1071955127940530202) (lf 893009) (lf 893009)) (node (lf 136905372803301) (lf 972867685371740196) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7822230220957885309074) (lf 3391845) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131404458745999) (lf 9150341752166807830558) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106505241) (lf 792708306576998408) (lf 48934106505241) (lf 48934106505241)) (node (lf 1974385) (lf 14898937936) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521691) (lf 1080971123422527516) (lf 51129505521691) (lf 51129505521691)) (node (lf 1368215) (lf 9150593959243499175976) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520860) (lf 8560262105793049591822) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 974951)) (node (node (lf 15100813469) (lf 1026927929504596020) (lf 15100813469) (lf 15100813469)) (node (lf 17114341567) (lf 9371846805035894243374) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 120956614574106) (lf 130307497681061) (lf 130307497681061)) (lf 17114734817))) (node (node (node (lf 1171471) (lf 3391797) (lf 1171471) (lf 1171471)) (node (lf 128105521160329) (lf 8855193843688383250456) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 98418102501424) (lf 14430134419) (lf 14430134419)) (node (lf 15906726115) (lf 891806190077001770) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 6862999530218191224862) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441764505) (lf 972852292208951304) (lf 119311441764505) (lf 119311441764505)) (node (lf 132507192107185) (lf 129757942218856) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832378013) (lf 1080971123556745246) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 954858784151683116) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 7305676346494193844244) (lf 140202699612375) (lf 140202699612375)) (lf 16712016057)) (node (node (lf 1351717) (lf 963877535526600768) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 8265042170506912530496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365639) (lf 8560280126788628873242) (lf 61029808365639) (lf 61029808365639)) (lf 1144052859925168320)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 1035944475614822484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 8265105231896812109908) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 972865486348484640) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 96767761825928) (lf 3490121) (lf 96767761825928) (lf 96767761825928)) (node (lf 3288703019) (lf 9150593950447406153752) (lf 3288703019) (lf 3288703019)) (node (lf 1098999269854716052) (lf 15972810803) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 138554573168874) (lf 130853695766576) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 119309428007061) (lf 3506559) (lf 119309428007061) (lf 119309428007061)) (node (lf 1532083) (lf 1080956277062205480) (lf 1532083) (lf 1532083)) (node (lf 9150562459341049888920) (lf 8560009904213916385294) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2056439) (lf 1062977062656868432) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843104918) (lf 107214866432044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389140539) (lf 1035937872303685676) (lf 8389140539) (lf 8389140539)) (node (lf 12986944728738600517664) (lf 972858889278717972) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 14020088513050675347548))) (node (node (node (lf 1006706695) (lf 3178785) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839325832) (lf 135798813491208) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129453998121) (lf 8707655926492527198244) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840616371656237074) (lf 3195229) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 91277957943850287122169894) (lf 8855247889082935050268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076770979996205891734) (lf 87970057289736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203907735727) (lf 8781650074967428808752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102815008792731) (lf 1144021517937393688) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 9150485872852442087464) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 9530114062) (lf 68725987057693) (lf 68725987057693)) (lf 16980582645)) (node (node (lf 10625756967207516225560) (lf 963877534318641198) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11658900736126092673052) (lf 8264979110216524578862) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15504007331) (lf 7305649328194964455450) (lf 15504007331) (lf 15504007331)) (lf 17114718431))) (node (node (node (lf 9740205152083657170950) (lf 3195179) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 6198808653873847435288) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 87966299349024) (lf 13893165199) (lf 13893165199)) (node (lf 128108474212521) (lf 7305703380186586021930) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651726) (lf 900806791724892190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287332377) (lf 8781442887394336833544) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856913489) (lf 120960775323736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214830101) (lf 878294296917508126) (lf 2214830101) (lf 2214830101)) (node (lf 4362543157) (lf 8855464068462118993960) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 6051225691885624573972) (lf 69825498701911) (lf 69825498701911)) (lf 2023655)) (node (node (lf 8265006124671624773784) (lf 1135014320561684532) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 9298167915131978907694) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 130852219371546) (lf 134706081079461) (lf 134706081079461)) (lf 16980582625))) (node (node (node (lf 1215997190170861574) (lf 3473719) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8560118009301034123400) (lf 954846689523761176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 64327672078421) (lf 13289021510) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846282987) (lf 972870983906623530) (lf 16846282987) (lf 16846282987))) (node (node (lf 48930482233365) (lf 3408249) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124835161333678124) (lf 9150422816960100646942) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136903762043081) (lf 8560262102494514708488) (lf 136903762043081) (lf 136903762043081)) (node (lf 16175177961) (lf 1044943972181082182) (lf 16175177961) (lf 16175177961))) (node (node (lf 18144022454295) (lf 878297596123529256) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622825) (lf 1116988373152940076) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 8707628896098669903892) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2056315)) (node (node (lf 55528894341157) (lf 1080971125838446656) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 90170691190816) (lf 128108608643271) (lf 128108608643271)) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 963880284506996808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 8412724213885960978504) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 792721500716531744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 13892968591) (lf 3350935) (lf 13892968591) (lf 13892968591)) (node (lf 1342097980676988962) (lf 9150395792063801491480) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 12544308438262711230484) (lf 16577658968) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1941613) (lf 8191345254109859774506) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252196339615170568) (lf 3539321) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953460911) (lf 9150485867354883948574) (lf 12953460911) (lf 12953460911)) (node (lf 123709622493337) (lf 8781695088973470040072) (lf 123709622493337) (lf 123709622493337)) (node (lf 958563) (lf 8707854103567829532742) (lf 958563) (lf 958563))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959775259) (lf 1008905279020367916) (lf 3959775259) (lf 3959775259)) (node (lf 1843297) (lf 8560081965106489327636) (lf 1843297) (lf 1843297)) (lf 16980599019))) (node (node (node (lf 1089541) (lf 3293461) (lf 1089541) (lf 1089541)) (node (lf 6912532515) (lf 1008923977362178134) (lf 6912532515) (lf 6912532515)) (node (lf 48933703852041) (lf 9298276029010826690656) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 8117540257918819696672) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3260753) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 8855193845887406506012) (lf 3288703013) (lf 3288703013)) (node (lf 103367511432038939215151126) (lf 122057803939920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856897071) (lf 8560181059691454447664) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7969714099905612644488) (lf 878304192119652376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825639445) (lf 7379535391378320605224) (lf 3825639445) (lf 3825639445)) (node (lf 16846135515) (lf 93468018163726) (lf 16846135515) (lf 16846135515)) (node (lf 1859795) (lf 8707863122861712195676) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 123158389325868) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362510365) (lf 1080980466318344236) (lf 4362510365) (lf 4362510365)) (node (lf 123710025179297) (lf 8117540251321749930004) (lf 123710025179297) (lf 123710025179297)) (lf 16980549853))) (node (node (node (lf 13355786375) (lf 3326241) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 1135032463510175844) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 12013699092) (lf 1794255) (lf 1794255)) (node (lf 128108608659625) (lf 120957285662756) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516339658901) (lf 3277151) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221903) (lf 8855337961075482624028) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106603593) (lf 8707601867903835865096) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773452463) (lf 120959567364166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981871590655615122) (lf 878304192388087836) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023609) (lf 8855392010868080934952) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 129751902421006) (lf 139103053766813) (lf 139103053766813)) (lf 16980549845)) (node (node (lf 106113677910169) (lf 1116999921649516590) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 7822320302841473335342) (lf 4228341807) (lf 4228341807)) (node (lf 64328477483045) (lf 96767358402586) (lf 64328477483045) (lf 64328477483045)) (lf 17114833145))) (node (node (node (lf 11342651529) (lf 3457327) (lf 11342651529) (lf 11342651529)) (node (lf 97318121808009) (lf 7895909108658213191704) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192777) (lf 12013830180) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579048063176) (lf 11409162282) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671562903) (lf 3260783) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 1116979577059901470) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 122054918258696) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129722499121) (lf 122060555403356) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805813403) (lf 878307491057238046) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 9150620980841263448104) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145255452702) (lf 8781343814799604269076) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 13872496543863466033208)) (node (node (lf 11208532131) (lf 1008913531397734458) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 8855446060660679245876) (lf 4362477601) (lf 4362477601)) (node (lf 1099008067021611172) (lf 972862187813601306) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 16712081633)))) (node (node (node (node (lf 1161947396767268868) (lf 3293449) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125906229469349) (lf 1080973874818842696) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 9150611991234194735176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 118757993938976) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1450127) (lf 3547567) (lf 1450127) (lf 1450127)) (node (lf 102816082649251) (lf 8265042148516679974936) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510599237781) (lf 14899634270) (lf 121510599237781) (lf 121510599237781)) (node (lf 68726792429613) (lf 108863462883376) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 16174817457) (lf 783718697226567720) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930377) (lf 8559955861018387841038) (lf 136904298930377) (lf 136904298930377)) (node (lf 811091) (lf 999917870841004112) (lf 811091) (lf 811091))) (node (node (lf 105014032031887) (lf 1035935127954047016) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078634) (lf 1116994970222805036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018385) (lf 120956211920916) (lf 53332690018385) (lf 53332690018385)) (lf 17114816731))) (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 11342766215) (lf 1117010368419266646) (lf 11342766215) (lf 11342766215)) (node (lf 12101532535098593320968) (lf 9298276031209849946212) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129454227529) (lf 93469494558756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 1080949679992438812) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 8707502788712033533960) (lf 122610110881991) (lf 122610110881991)) (node (lf 1648379043718676526) (lf 1044931877553176624) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 7969822190145161560200) (lf 963877532842246168) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 134702322458773) (lf 7379562412976084877352) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070875) (lf 7305703364793423233038) (lf 14967070875) (lf 14967070875)) (lf 8121131109)) (node (node (lf 35736342732825) (lf 136352529055788) (lf 35736342732825) (lf 35736342732825)) (node (lf 8389140509) (lf 1026943867054456876) (lf 8389140509) (lf 8389140509)) (node (lf 15101304993) (lf 8707908119275567382548) (lf 15101304993) (lf 15101304993)) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3260709) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 1144040762276560998) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925339) (lf 98416626106394) (lf 1925339) (lf 1925339)) (node (lf 136904835915977) (lf 130852890460196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136348821) (lf 3473761) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458746027) (lf 6862945487022662680606) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526963769431) (lf 8560054936911655288840) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372026984762365821102) (lf 130855172161606) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1286173) (lf 963877533110681628) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 9150548923247225389096) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 8560181040999756775438) (lf 139103053717661) (lf 139103053717661)) (lf 16443416757)) (node (node (lf 10805813401) (lf 878307492533633076) (lf 10805813401) (lf 10805813401)) (node (lf 12953575611) (lf 8855337970971087274030) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418583777316) (lf 108861986488346) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 17114800369))) (node (node (node (lf 7379454317793297612932) (lf 3260721) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 7084261376612771282968) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698586323) (lf 12013879338) (lf 14698586323) (lf 14698586323)) (node (lf 9150666052579047833768) (lf 127554758180906) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671546503) (lf 3441009) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446959) (lf 8264925058224903012382) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622509781) (lf 891787498379329544) (lf 123709622509781) (lf 123709622509781)) (node (lf 13577312604388730732592) (lf 127558247841886) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832345243) (lf 1008913529518686238) (lf 14832345243) (lf 14832345243)) (node (lf 12416622761) (lf 837765192095219756) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 738671708118220820) (lf 123710025162911) (lf 123710025162911)) (lf 16712114393)) (node (node (lf 15235080355) (lf 1144021520219095098) (lf 15235080355) (lf 15235080355)) (node (lf 12953526449) (lf 8855446063959214129210) (lf 12953526449) (lf 12953526449)) (node (lf 61029942616135) (lf 1071941381092147226) (lf 61029942616135) (lf 61029942616135)) (lf 1144052860462170336)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 1026919682362613922) (lf 963886881576763476) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 129753110380576) (lf 1908841) (lf 1908841))) (node (node (lf 1450121) (lf 3293511) (lf 1450121) (lf 1450121)) (node (lf 128655344099490) (lf 9150539907251877609496) (lf 128655344099490) (lf 128655344099490)) (node (lf 990910679573217428) (lf 16577790056) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104396091621) (lf 122057602613296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 119307817394325) (lf 3408255) (lf 119307817394325) (lf 119307817394325)) (node (lf 417827) (lf 900812289283031080) (lf 417827) (lf 417827)) (node (lf 9150593986187843240136) (lf 6272613639069771235342) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2007267) (lf 999920069864292432) (lf 2007267) (lf 2007267))) (node (node (lf 122608365592719) (lf 1144021519011135528) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362559541) (lf 963880277192015916) (lf 4362559541) (lf 4362559541)) (node (lf 53332555800609) (lf 130851816718356) (lf 53332555800609) (lf 53332555800609)) (lf 9372081034554964132026))) (node (node (node (lf 1351813) (lf 3277083) (lf 1351813) (lf 1351813)) (node (lf 11745419399) (lf 1035951072684589152) (lf 11745419399) (lf 11745419399)) (node (lf 128107668906121) (lf 792708304630841352) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731139051561) (lf 792723699739787300) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (node (lf 34637904994319) (lf 7379508363183486566428) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976533143) (lf 8707529810309797806088) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735783) (lf 8707854091473201627184) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1270046982769180699) (lf 1080971123154092056) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9002839869819446395028) (lf 8412616109902717845544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 8560081961807954444302) (lf 1810525) (lf 1810525)) (lf 8389566549)) (node (node (lf 10625612834976808796184) (lf 878307492130979886) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11658630516849915559964) (lf 1144039658134208556) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15504023779) (lf 720660608143589402) (lf 15504023779) (lf 15504023779)) (lf 17114816751))) (node (node (node (lf 9740061028098481635332) (lf 3457321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 89464347826477860678582280) (lf 1135043458626453624) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 893021) (lf 1112519960179884058) (lf 893021) (lf 893021)) (node (lf 132506789388489) (lf 1044925280483409956) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822230218758660702340) (lf 3424613) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010555477762724118670) (lf 783713199668428830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526426882073) (lf 8117360100739585015816) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856946281) (lf 15570108496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946378261) (lf 1116999920441557020) (lf 1946378261) (lf 1946378261)) (node (lf 2023591) (lf 9298167911833444024360) (lf 2023591) (lf 2023591)) (node (lf 1135028616763703452) (lf 8560280120191559106574) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 974935)) (node (node (lf 12953329817) (lf 1035935128759353396) (lf 12953329817) (lf 12953329817)) (node (lf 12819325103) (lf 8412724199592309817390) (lf 12819325103) (lf 12819325103)) (node (lf 134706081112293) (lf 122056126218266) (lf 134706081112293) (lf 134706081112293)) (lf 17114734785))) (node (node (node (lf 148436083138566) (lf 3359031) (lf 148436083138566) (lf 148436083138566)) (node (lf 6789194545579406164104) (lf 783709901133545496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14698569875) (lf 135801497845808) (lf 14698569875) (lf 14698569875)) (node (lf 16846266603) (lf 7969885246033140170794) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 7084360459103108497438) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709622509769) (lf 999873890375827464) (lf 123709622509769) (lf 123709622509769)) (node (lf 16175194345) (lf 130857453863016) (lf 16175194345) (lf 16175194345))) (node (node (lf 14832345237) (lf 1116999920575774750) (lf 14832345237) (lf 14832345237)) (node (lf 12953526425) (lf 1008901980485435436) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 765693305882492948) (lf 122610245099679) (lf 122610245099679)) (lf 16711884985)) (node (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 8412616123096857378880) (lf 1630403) (lf 1630403)) (node (lf 61029808136231) (lf 8707863086577828479002) (lf 61029808136231) (lf 61029808136231)) (lf 1144050660901912768)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 1026919682362613892) (lf 1080980471888609364) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57730333745223) (lf 9150548947436481200212) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498665) (lf 990879885126402080) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (node (lf 59926672416811) (lf 9298167903037351002136) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 15973376110) (lf 1761367) (lf 1761367)) (node (lf 138554371817700) (lf 891809488611885104) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 119307817394313) (lf 878288798956634136) (lf 119307817394313) (lf 119307817394313)) (node (lf 1466531) (lf 1116985074618040360) (lf 1466531) (lf 1466531)) (node (lf 9150593986187843141784) (lf 8781370833098833657870) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023651) (lf 1071984262045827152) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104910) (lf 107215269134380) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3959857197) (lf 1080973869248479276) (lf 3959857197) (lf 3959857197)) (node (lf 123710025212121) (lf 990873288056635412) (lf 123710025212121) (lf 123710025212121)) (lf 16980599021))) (node (node (node (lf 4764803079) (lf 3211553) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258696) (lf 990890333439754248) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500509225) (lf 8781442902787499622436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980840616371454885892) (lf 3244381) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524510375) (lf 7084387479601361141788) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061472918) (lf 720650712538939400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507191861423) (lf 8707908134668730171440) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 102814874558611) (lf 878288799225069596) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515699) (lf 9298059825442386935848) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 118756785979406) (lf 68725718556701) (lf 68725718556701)) (lf 16712114405)) (node (node (lf 10625756967207516209176) (lf 1008913530592428078) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 8412553062806469427246) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 738675006653104154) (lf 15772442787) (lf 15772442787)) (lf 17114718399))) (node (node (node (lf 9740205152083657170948) (lf 3244331) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447402149) (lf 702645107706527768) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 98417028759584) (lf 16040845519) (lf 16040845519)) (node (lf 136905372803273) (lf 792726998274670634) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080579607) (lf 3195245) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 963857187447603230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526426865737) (lf 108860778528776) (lf 66526426865737) (lf 66526426865737)) (node (lf 62129856913457) (lf 122060286967896) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 51129505521685) (lf 107212987269150) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639449) (lf 9150611973642008690728) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 6272586620770541846548) (lf 53332690001951) (lf 53332690001951)) (lf 2023639)) (node (node (lf 1335331) (lf 1144021519816441908) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 9298185929530488422446) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 891797393983979546) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 16980582593))) (node (node (node (lf 10671480967) (lf 3522871) (lf 10671480967) (lf 10671480967)) (node (lf 8560118009301034107016) (lf 1008889885857513496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 51133264076821) (lf 16577511494) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040943787) (lf 990885382684540970) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945329673) (lf 3424633) (lf 48929945329673) (lf 48929945329673)) (node (lf 11216124835161333678120) (lf 8265006123018195828766) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 119311441666201) (lf 8560280116893024223240) (lf 119311441666201) (lf 119311441666201)) (node (lf 132507057856689) (lf 8191327255104513048646) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18144022454287) (lf 878300894658461736) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 1135002771930857516) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 96766955749396) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8523849851)) (node (node (lf 88253503491431971867082756) (lf 1116999922857476160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 8855446067257749012544) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 738678305187987488) (lf 131407277777095) (lf 131407277777095)) (lf 3227907))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608580) (lf 1008916280780783688) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007083520135) (lf 9298167929425630068808) (lf 127007083520135) (lf 127007083520135)) (node (lf 127008828350631) (lf 8191147090228696973344) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 927837191354310790) (lf 3375425) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1342104577880981547) (lf 7379535382582227583000) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121510599237843) (lf 14764703795) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727060930661) (lf 8560280135584721895466) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 84628054252200188107210760) (lf 3187075) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16174686383) (lf 8855446048566051340318) (lf 16174686383) (lf 16174686383)) (node (lf 136903762026697) (lf 8781713103371979554824) (lf 136903762026697) (lf 136903762026697)) (node (lf 958547) (lf 8781641079862801956934) (lf 958547) (lf 958547))) (node (node (lf 105014166282395) (lf 963877533915988008) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911211163) (lf 1026919677798285356) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051161) (lf 108861583835156) (lf 53332690051161) (lf 53332690051161)) (lf 16980599003))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 6912598055) (lf 1026938375871692886) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874249) (lf 8855473108646722584676) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 8191327234213792120864) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3293521) (lf 14161191059) (lf 14161191059)) (node (lf 59926672416805) (lf 810733698323677212) (lf 59926672416805) (lf 59926672416805)) (node (lf 103367511405016791359471638) (lf 135804584968272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826572574767) (lf 972874282441506864) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7969822190145161576596) (lf 878307490654584856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557072917) (lf 8264979106917989695528) (lf 3557072917) (lf 3557072917)) (node (lf 14832853147) (lf 765690007347609614) (lf 14832853147) (lf 14832853147)) (node (lf 9224480056518695862450) (lf 8781713156148537688168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 35736342749209) (lf 125357412614188) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389140533) (lf 1008923970718318636) (lf 8389140533) (lf 8389140533)) (node (lf 15101321377) (lf 8707836061681529323540) (lf 15101321377) (lf 15101321377)) (lf 16980484317))) (node (node (node (lf 11208351879) (lf 3178789) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 1080990367493259366) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925327) (lf 16577101844) (lf 1925327) (lf 1925327)) (node (lf 136905372803303) (lf 122056797306916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108525703317) (lf 3293535) (lf 117108525703317) (lf 117108525703317)) (node (lf 96218744414351) (lf 8855446047466539712540) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882133) (lf 93467615510536) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372026984762366017742) (lf 122059079008326) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981886983952629915) (lf 878307490923020316) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564851) (lf 9150539916047970631720) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 130851414065166) (lf 139103322218709) (lf 139103322218709)) (lf 16980549813)) (node (node (lf 123705863954585) (lf 1135014320159031342) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 7896107279136445759534) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418583777378) (lf 7305703371390492999706) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 17114833137))) (node (node (node (lf 13490135177) (lf 3178801) (lf 13490135177) (lf 13490135177)) (node (lf 128104984289445) (lf 8264843990133075312664) (lf 128104984289445) (lf 128104984289445)) (node (lf 1513271053890756680) (lf 16577232932) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9150666052579048063144) (lf 118758665027626) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429659287) (lf 3285391) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688749) (lf 1144001175226777630) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769369) (lf 127552476479496) (lf 66526963769369) (lf 66526963769369)) (node (lf 62129454063665) (lf 127558113624156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506840682651) (lf 900827138461597726) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639529) (lf 9150666016837537234984) (lf 8120639529) (lf 8120639529)) (node (lf 1576329145188270110) (lf 87970862596116) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 113643491687329514818043960)) (node (node (lf 11476967587) (lf 1026927929907249210) (lf 11476967587) (lf 11476967587)) (node (lf 11806208975238511067168) (lf 8265042167208377647162) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892455) (lf 990876586591518746) (lf 1892455) (lf 1892455)) (lf 16712081601)))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 1117002671837872200) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 9298185943824139583560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 120957017227296) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805698697) (lf 3162439) (lf 10805698697) (lf 10805698697)) (node (lf 102266259726498) (lf 8855337958876459368472) (lf 102266259726498) (lf 102266259726498)) (node (lf 134704738771093) (lf 16577708126) (lf 134704738771093) (lf 134704738771093)) (node (lf 13429788193594314358828) (lf 11811815472) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 119307817394327) (lf 3441021) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080969475564880040) (lf 810740295393443880) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123709622395033) (lf 8707529813608332689422) (lf 123709622395033) (lf 123709622395033)) (node (lf 111830139851395718072385586) (lf 1044953867785797712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218076303) (lf 1080971124227833896) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126004372998078618) (lf 900825483422728236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018337) (lf 122055723565076) (lf 53332690018337) (lf 53332690018337)) (lf 17114816699))) (node (node (node (lf 10000343173) (lf 3162395) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 1135024766928781398) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906183) (lf 9372063007504822370404) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129454227497) (lf 7305676355290286866468) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 26941189349391) (lf 1134992876326191132) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110881943) (lf 81372987424776) (lf 122610110881943) (lf 122610110881943)) (node (lf 1648386740367253550) (lf 1062946276331094064) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 32437673615379) (lf 1008913529116033048) (lf 32437673615379) (lf 32437673615379)) (node (lf 828761849185206420) (lf 7822320299542938452008) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569883) (lf 792711605111881742) (lf 14698569883) (lf 14698569883)) (lf 8121131093)) (node (node (lf 53328528777241) (lf 138551552344108) (lf 53328528777241) (lf 53328528777241)) (node (lf 8389042221) (lf 1117015860944044076) (lf 8389042221) (lf 8389042221)) (node (lf 15101272225) (lf 8781695095570539806740) (lf 15101272225) (lf 15101272225)) (lf 69827243663455))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860678582308) (lf 1117024662070427760) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128657491869890) (lf 135800021450778) (lf 128657491869890) (lf 128657491869890)) (node (lf 136904835915945) (lf 891802891542118436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384971407) (lf 7379454321087469649950) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348761) (lf 8707628889501600137224) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372026984762097385646) (lf 14496235600) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236565) (lf 1008913529384468508) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564823) (lf 8412724196293774934056) (lf 1564823) (lf 1564823)) (node (lf 1135030266232520916) (lf 990869989521752078) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 991351)) (node (node (lf 106113677893785) (lf 900827139937992756) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 9150485876150976970798) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 10335420442) (lf 130307766132963) (lf 130307766132963)) (lf 17114800353))) (node (node (node (lf 1286277) (lf 3309873) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 756688303235072024) (lf 128105521225897) (lf 128105521225897)) (node (lf 14295916691) (lf 12013928496) (lf 14295916691) (lf 14295916691)) (node (lf 9150666052578913616040) (lf 129753781469226) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429708439) (lf 3457393) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 8412499010814847860766) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441764553) (lf 7969885227341442498568) (lf 119311441764553) (lf 119311441764553)) (node (lf 132507192107241) (lf 129757271130206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805813397) (lf 1026927928028200990) (lf 10805813397) (lf 10805813397)) (node (lf 12416622745) (lf 864786790262095916) (lf 12416622745) (lf 12416622745)) (node (lf 123710025097375) (lf 8707601874500905631764) (lf 123710025097375) (lf 123710025097375)) (lf 136905641238713)) (node (node (lf 15235113123) (lf 900827140743299136) (lf 15235113123) (lf 15235113123)) (node (lf 12953526433) (lf 9150593969139103825978) (lf 12953526433) (lf 12953526433)) (node (lf 61029942616103) (lf 8117540254620284813338) (lf 61029942616103) (lf 61029942616103)) (lf 1144052860462170304)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 1008922877850550356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 48933703852103) (lf 9150666034429723279432) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243941) (lf 130852622024736) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1450145) (lf 3342663) (lf 1450145) (lf 1450145)) (node (lf 1053944579064422562) (lf 8265105198911463276568) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1098997070630109332) (lf 15839158380) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135039063399416036) (lf 127555160834096) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 101715094446217) (lf 3441023) (lf 101715094446217) (lf 101715094446217)) (node (lf 417811) (lf 1008898681950535720) (lf 417811) (lf 417811)) (node (lf 8265118743802991411352) (lf 87970459942926) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2007251) (lf 1044957166320730192) (lf 2007251) (lf 2007251))) (node (node (lf 7010483411371519295630) (lf 107214061027372) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362559533) (lf 1008916274136809516) (lf 4362559533) (lf 4362559533)) (node (lf 53332555735073) (lf 891794095449096212) (lf 53332555735073) (lf 53332555735073)) (lf 2072701))) (node (node (node (lf 11074183301) (lf 3293467) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 1080987068958376032) (lf 15503581351) (lf 15503581351)) (node (lf 127557845983430) (lf 12013600776) (lf 127557845983430) (lf 127557845983430)) (node (lf 66528037642313) (lf 8117360116132747804708) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 83417800140907063963435012) (lf 3227993) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026184060943) (lf 7896017197248293535772) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061571270) (lf 84671522357256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192058063) (lf 8560289146082511536176) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1270046982634954770) (lf 1116999920173121560) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1098977826827436180) (lf 8486403086197690269736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057749) (lf 8707655914397899292686) (lf 68725987057749) (lf 68725987057749)) (lf 7852564565)) (node (node (lf 10625756950164884652056) (lf 900827139535339566) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11658900736126495391788) (lf 1144050653250650156) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15369789603) (lf 8560009910810986151962) (lf 15369789603) (lf 15369789603)) (lf 17114816735))) (node (node (node (lf 9740205143286557491204) (lf 3522857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 89464347826477860678565896) (lf 1144050657881211000) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972615) (lf 12013797408) (lf 14966972615) (lf 14966972615)) (node (lf 136904835899593) (lf 8560289139485441769508) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 810734797835304990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332425) (lf 8191147077034557440008) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129856946257) (lf 15838576720) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129237069845) (lf 1135014318951071772) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023575) (lf 9371954888128416448552) (lf 2023575) (lf 2023575)) (node (lf 1135030266232471708) (lf 8707854072781503954958) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2040055)) (node (node (lf 15100813465) (lf 1080971125033140276) (lf 15100813465) (lf 15100813465)) (node (lf 12819325087) (lf 8855446057362144362542) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 127553684439066) (lf 130307766132901) (lf 130307766132901)) (lf 17114603713))) (node (node (node (lf 148437156880390) (lf 3408183) (lf 148437156880390) (lf 148437156880390)) (node (lf 8560118009301034123428) (lf 810731499300421656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8043744303020015894674) (lf 1112516663121346608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906726059) (lf 8117459198623085019178) (lf 15906726059) (lf 15906726059))) (node (node (lf 18143619768329) (lf 3252619) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681343016) (lf 9297969747952281223198) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136904298930391) (lf 1044909887320621064) (lf 136904298930391) (lf 136904298930391)) (node (lf 132507192074417) (lf 130857722298476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 990879889489084564) (lf 1144021518340046878) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711688377) (lf 1026916379263352876) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 8117333085738890510356) (lf 140202699579551) (lf 140202699579551)) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 1026927930309902400) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 8486403099391829803072) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118798886) (lf 8707908122574102265882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1135043461647171776)))) (node (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1117009268907638868) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 9150593983432754987092) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 999887084515360800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 8855148809891132719132) (lf 3020251173) (lf 3020251173)) (node (lf 52232775721031) (lf 16577839214) (lf 52232775721031) (lf 52232775721031)) (node (lf 138554573168868) (lf 7969885249331675054128) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 119309428072601) (lf 878294296514854936) (lf 119309428072601) (lf 119309428072601)) (node (lf 1466515) (lf 1144006672784916520) (lf 1466515) (lf 1466515)) (node (lf 9150593986187708924056) (lf 90169483231246) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056419) (lf 8191345279398627213400) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843072142) (lf 109964249595948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389091381) (lf 1117002666804314156) (lf 8389091381) (lf 8389091381)) (node (lf 15101321437) (lf 999880487445594132) (lf 15101321437) (lf 15101321437)) (lf 16980599005))) (node (node (node (lf 4764852231) (lf 3244321) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 1035953271707844708) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 12013649934) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404901) (lf 108862657576996) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 83418980840616371656237060) (lf 3162463) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015240155307) (lf 8412553052910864777244) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076798001593970114710) (lf 6493992579054663139336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773485287) (lf 8781695110963702595632) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120409073885339) (lf 878294296783290396) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 9371846801737359360040) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 120955809267726) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16712114389)) (node (node (lf 10805829789) (lf 1026927929101942830) (lf 10805829789) (lf 10805829789)) (node (lf 4362592315) (lf 9150422825756193669166) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 93468823470106) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 17114587327))) (node (node (node (lf 10268778631) (lf 3260715) (lf 10268778631) (lf 10268778631)) (node (lf 128104984289447) (lf 6420169582758764707864) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972559) (lf 87968916832288) (lf 14966972559) (lf 14966972559)) (node (lf 136905372803241) (lf 8191147095726255112234) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959233624260750) (lf 1008893184392396830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972287513) (lf 9127460872) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129856716849) (lf 127557845188696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6241394717) (lf 878297595452440606) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 9298185926231953539112) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 84672327663636) (lf 69825498701855) (lf 69825498701855)) (lf 2039929)) (node (node (lf 2617548835) (lf 878307492936286266) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 9371972905825460846638) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040484) (lf 8117459189826991996954) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 16980517089))) (node (node (node (lf 11745222791) (lf 3178813) (lf 11745222791) (lf 11745222791)) (node (lf 1400875) (lf 1080947480969183256) (lf 1400875) (lf 1400875)) (node (lf 12544308438262711230546) (lf 1466448) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 15772442795) (lf 999892582073499690) (lf 15772442795) (lf 15772442795))) (node (node (lf 31338296188937) (lf 3449251) (lf 31338296188937) (lf 31338296188937)) (node (lf 11216124835161333661736) (lf 7896107270340352737310) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 136903762043033) (lf 8560289124092278980616) (lf 136903762043033) (lf 136903762043033)) (node (lf 16175177905) (lf 8560262136579375169606) (lf 16175177905) (lf 16175177905))) (node (node (lf 34636831121435) (lf 878304193193394216) (lf 34636831121435) (lf 34636831121435)) (node (lf 9150449853405299277976) (lf 1144009971319816236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 7305703368091958116372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8389615675)) (node (node (lf 88255274414894044227608610) (lf 1135014321366990912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1468220762355195910) (lf 8265105225299742343240) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 131407277777063) (lf 93469226123296) (lf 131407277777063) (lf 131407277777063)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p35190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10322dfc3f90b7d07c618e81f09e5f11647a74f2b8eba3cba5a0c75d1e5512de3ae84b6897f1d7425f44b98eba12e225ec75d0979239e32c8b40918b239c462507788b2113a837c52520dd23a601881e70045232646488e8a0eb00dc10b50738082010c1ac5071804e03f402b480f910a203a82ec67d05820a4247ac1010b2a06f243bc03d20b91c3e19d870f11ea21da10ec26b06b1085610e8013042941be2918726a0db4084363506b84e60d62834c7ff106d21f619d888d10f940de3b8851e906324244184de7859e40f2420d037108136d66f3815902be36d26f3ce1d02a2379a833c37307e54196244848f0e4d406633f90189eef147c3378f770cc9418e337866d0b6a184a830c24b00b5417e1fb844ea0bb040420f80569e7b0c6c79e505b85960d6282cc37520af40cc091438f86360f5c1c7505587a20fcc1a1819aa0a7040402b505192f226741748996a09f0c6c1c744bb8eba12ea826c32101a9412e80081b4905f20bc05c8907103941261f282faa08f079c14a4871910a21c2822c46b0e4d410e2ce848d0aa141061258f74a07f168c815503d8cfa1b3281dc03302d2029406b50398032085a81bc8e7101540d6080805a903f201c02ec909103d016e02e800100b53ce679c837520670d3c1f94fc38eba3f0a410c8f7104140c61fc867f089d40be0da902d905e241c41d502b8dea40a63b887ec9f9b14847e65027837a40964548845910a2112811c44f204319ec33c8726a037109c80d501f87ca06e2456c36b07e520a641488aca03b027c05b501b8496016280cc1ef052d405e3dd86cca02b24f40e48946a02700d403850118f120e32807c44f201b0fe4393500b8cfa113a440c909110140261ba83f290b30ee442c890710fd401e01a900583ce084a441c8e71105400e37a87b50d99400647388409fff216448388669177242445d4ffb8a421eec7fd4ffd8a423fee2cf857e9ff30b3c7fbc67d1ef53fd60528b4c9fe719f414b4ff1814a3fbe29681449fdb21bc4534feb8eba1d642c14fe98eba1d642bc476f8ede1c9a41ac8e710693f9e37c86cc9fcb3b6c2cc8e0e87df079c10b43eb87d60fbc1ac4f1f863e0c740114e298e06092c59c4e279c4e164c2cc8e289c4f3c7c2cb8e269fc71fdc35d87f090df23244374fe1802201c27efc273022e01b22c0c677089d15f62c084450af93f76223844d0af53f6e07584b89fb30dec13d4fd78efa1d4435387b09fab0c64062836f06650e2e18d838a9fa701d47e8c0571023204448388049f9f0d0c19f81a09f9b16842a9438b87ae0e2a404c8f710113e7e23c854e92233e7c48848dd921223727e5c7cd0a393f261a1833f032d244e48989109f8f05f46994fc5830a04ca7e1c0ef08d612ea7e0c353032d3efe44988f710293ef603a8fbb800e04ca7dcc64b1f693ede2d985c69f6b08bc3074fb387fa1a8c7664fb18b9e1c9a7d7cdb3030a38427d6c37900ca048a7d5c4870e4d3ea611582d49f4f04540674fa587ba1b2a7d1c74f0e5e3d043b388af9f3e22ba198c3190e8e0dbc1984fa1921a22b27cdcf9b02093e3e18c836b1f1d3e7e48988f89f330d9c3a78f989f3b3e5c12a485591e2215247ec8ff11f9041e0838f9b9002240a19bc319066d3e6612a87671f2f215447889009f2b0c641b58332833b0f7c0cb419983320d3c0ce4f93887614527c8c3191f1f1d1c19948f38b6a177246dc8f111b520a648688289007200c479870e9f1b0b6c4134f8b8b6a183a439c90d10e521d640188750675236648988d891df23c44774f8999720e146644f87886a0474036482b81e60d62400c80110553e1618d87590f1e1c9a7c1c31906610cd618c83349f0304640364f7f83ee093a16dc913115d0b6616c834d05b53df633b8f7b83ce0a427bcc0e702513d460f2823a9047239c4114b4d8a4e0512197c319065d2d1e18d878907212d063ab873d1529221e18d838a87830f041f3833b1ea2221a2f2c7571681177e3ad82330b761832096c5df0e2a1792092c12d0686049254dc7490bb92a661bc827a90cb0fb41f48358893712b4206440f87ea103a24ac4950e2e126a308c8f110c9038e1bc831f01c63cfa13ec22f0c2109e613c834104f92a561bd877895272a4c54a8a9909862a6a5a1c0cb092d2d061be8778952f2a5c5a68b5309862d1a54bca971692131c5a14a97899a13645a04a9395222a5c2638a929523133426c8a909eef0de479f4f7588423d5a7b9c90710b13dc60a685549edf0b043654f6d82fa3dae01f807490c300a412380588fff1ffc4304f698ce2113a427c8c9109d3d9e29487269ecb0f6c1ac4f639e860a1242dc90910b53d8601d80769ebf00fc7aec2b700ed3d6e03b8f439e86216a7acc52d089d3d5e01e80589eab0ac414248f5921a23d2447c907111d3d4e4248909100d3d4648988749e9f008400c85fd081d3d3601f80769e97241c4084f49900a3d1e483882e9e8b20c47a1c9091025212e47b884a919f23444674f4188d2129279fc75b045e0d6279ec3d90f1e0e3a107c461010d0826104820f00453cee1ba81cf024d3ce61ba81d502553cde3ac86c51e6b08dc3094f339e6630c43178b649e67185c30e8b669e63185c30d8c169e5f13f47954f2d896e12fc073851e9e57039c25c426f84de097c1ac4f298b6617da3b0c74f0ec12a161ad83631509) (ReplayFast.packedGroup 6 0x425e84b8804a367058c0c48ffaa3631d5c33351af83ba0032876c69f0d321e1487651ad8f4e16b42a9844d0d2d46ae0bc888ca35307840065091903622a246fc09f2121214642888dea34f203c454504d90920034101809d209946963d3854ea347201c4028849111e080430b8400a3430784100519f88be15ea8cec2f900f2466e7a58866a333167c2a9502387ea408a300c60106b1465e22b840ea32b005c03651938a5a067a840c29d210144ee89d844ea32319c4366518f829a01c28c6c18f1fe1462e22280831ff546260198070a30f1e248274f539ea60802841c41f2105461601180c30435460e2da8726a30314ac340844e94df0904537517f806645f60ba8070a08714840ba9042a2f7206c88e512d820244b28bcc6710de245de3dd86c6a2eb158c24e840ca04711648115173856e01e28b8c04507ea10c424d516f80160a128b6c35f0ec545ae15c8f4ca2d3204c4188132a2cf14842569163089e45962dc8412a2c712b48ae860d082545862a985510e8a1e14393515f885e2a4235fc521095a167420986bf0af145761fa842f093544de04f9136a2b70f5c0a4515985723d6c83d515782da01c28aac1830b1644aa8a9c5c10409454601e80270842400c84e910aa29f05f403c86ad119220628a6c0270076442c4028f4b2241452e0be8fa2a293449c03c512d807644b2848c03f02fa0034848514780aa0c8411e8212a28b16742a7506b84c241aa8a1c12102220d62807c5210b3a15442a9848b090e1e84877900ea2830dbc199513f85a20b4c1ac505b858e416a0c9c193032a0d6289ec4730975420e43b803d093e420a89dc1490f220e3289cc20b004544de0c08132a26b16a42a7448188d2129424088b19f4222c21ecc3d90f1e0e32899d02d036d44c60be9095026522d608d810d06b121f643e88b4a23711f488d512f9e8601e2880c3f5220144b60c1858f22574474894c1b7224f400440b51259e9644727c0c02f1f01448e0268358a24305f403a511f813e02e288ec18300e9446e07d80b8a23300bc88bc48d0232034288ac4a908ed444e15c8078a22319c47ac510f83de16fa886c2471ee9015e080803b00ad442e07c8056a21308ac16b510785220a5411583d505b92a4622c8a90a20b0abc03b5103802601c2058c1e1053207f405887fca20319c483b50ff812610ea87ec601082143ee33686950cd543e615e8290a1ef061403c50f5819e1d3406850f38f120e3a878c5ad0aa543be33a90ed8ce61c9a875c0cf01a243a63a68f82a1cf1d2c19b50e583de1782871c213042e176c19950e182f22d3286fc6ff21bb1e9c34d50db88020ab42f386caa1b3127c1ff507b83c241ea86bd06f0e4e19d422750d58f4e1a72869c4ab08ed4346298838902913f6e33884590dde3f6a867d07f10220152866c01d042d41d683a833281b310047df8f4c81a7036400880d2a19719dc14846938d26113a864c52f0e4d417e3d487a120de417c39350c78baa173c83785530aa21e847d550c5830a01d2861c7a30e4d43063d38696a17f0db419950bd86da1d3419950bb8ee216bc3fb50b98fee1fd43c187c2a16f0f643c787c29f6317547d850ab8da642aa85ac5b50c1942ce1578f4ca1630ae47b050af888e1a6219dc8db067542b633886f30d3142ae2e08698a15319c43778698826f027409b50a78dfa42962eb8698a1470f5482750a1827e14bc298829503de1c9a84fc479017142764478804a1371eec2bc50378b5e40da84cc09f02ae04ca076c793071d03a61ac80e901da008a84bcf4b00e9425641a881700e9424e04f8132a123204c03a4f639ec601ea847c1e105093d6622e8f58a11b0114011508b895a102a844c1dd07020a52843d0471ef60ab41c080771e8a04da842c36f1f05420e402888f07fd42061578f5b1e5141fe01d8f5c8ba307a42e8507d8b5e147283dc2b9050941e60f28022a023027c09b50038bda100244ac6ad119222527fdc0a502893f7e22c8fdb8bfa1b2a7d1c03b00e93d0622c840c8ba317442fc85be9e63116c02480869e5b19f41494f29855e0a1a6f3c26d00d92d0e0c28fc5000e01d2548c5fd081d23a602283f511d124363ae8f2c9217131c7d149098cf6400a483c02f1fbd126e22b849a91ff1d345a148f789ce2a42478c7531e5117de3a985f6894b1d5425248e18eaa3d023b2c74f0ec91da63a787688ec71d3c3b147678e9e1d9a253c755094d1ece3a887b28f631d443d843298c323cc2188c3110651235618d901091a311846f3488d88ba3fea42bc88d10ad20b6446882c8ff723fc3fd488591fe2352431c88510c5214644288509073221441c481b910a206a006c90900192126484884891672344459489b91a2226a46bc8f111ad2266478889891a7243448548bf921a234a3fec8f70ff922de47b88b6912723dc44947f9920e1fe243dc90711c121e648388be867721ec19d47fb90f20cea006c7fb00191ff63fe800c8ff31fe40064fd787923f5a7dac75b1f693ee63ad8fb89f1711cc7ed4f4f8eb63e2a54ac757152909f63ad827c88270fd4209440b87ea102a542c36515090e4e18d839287230c6c1c847c38eb21f0a1c6c31b071911de1fb84768ef31d5c3bc40ad863e02b2199c3190665183e3ad860e9e6b1d6c79a46138eb6184a305c75b0c1518363ad860c88230fd4208440d87ea)) (q (ReplayFast.packedGroup 6 0x60c01c9174a12f223c7a5803f23ee01d424e9204880300f4200508583ce0a3a25cc4ed097141f62eb869ea0ef166421281011fc72bfc2334f938a42167c8d24eb78a421602470c0e111c1121629b87350909395e1af87649cab013487e4dcb8ee241f2676c64720f930d6025912295333eb41a98a98983b05b48e04c03838615ea5fdc3271c952fd603381cd02492fce14d8e6e979f0c9c1528aa69797148422b85789793243428a4bc7803a004c06a4bc5849e2f067cb87669683025465a4b3b83ea392a59bcee119d2109476b4b31a34e119a597c67d16430fd483b4a61864e2982582ce151603056c6c94affa34e016a57cc04908b61032575c0e709752a5e01e90d89117143c0924611917e23ea302c17d0261151631c8f988a83007410c4525830a3e8a240c4e10e5e1d9221fd2351676187c59b43c18076425c02c42bb830a0e1457c424d8bfa1b2c16a80490826103c21784b883430aa47464129884a107c76041139d86043e20d8ece82132c143d285450342404c8428b050a8a404c04b80930f4a15043d39251021e06842918521088a068c09480af022a042408980331682022c06b81d50386005c00e824d0592496413a875b0e3a48bc20985e30dea300c914424d84fe149429385210d4214d49138ff3183a41bc8278f3d0c0a49142da8603077a09d4220824d087e33b45988bc115d633843aa8a9715fe08841b082e901c230d41e0424d849a33b45808ede849b110413a8aeb16422cc45e0824d166a2b3c5978a9716662cfc07087370abe1202126c221049a092c1f382bb0c22222a5e0cbfb17ea18cc5964b219dbe2a5c57f8b2104820ba472a8e570b1a2fca590cd351b96061475b4aeb97822f145758bd317962c845e78bc9178e0d84319855f01c2242a094c093160a1e942a09251021e068429185250a4e148422684451fc6413c8f08f3d069e0d4419f82cd0fea1b4483781290dea180c25f8f929fc72c142a29220960b068408785270a4a491c0ea8fe29603107c7644aff96022c142668afe983b149c2268445183a3cf43684fe39fc63cb2928c31d24a53f4601d8fd100ed493e6498427186d49362298c96a47700a4632410f8eae493c0d0837d0a4e11342229251021e142c92b906f24b2406479e86cd0fb249340d05239a47248ec66f525985920b341ac5257a49e1d5c3a89253889a494a92ac24316b5494692781a106fa1de437a87570ea2149c226844524a219043638f3d052949463a8844d24a241bc929c31b052949462fc910ea49f06843d2873f249b07342ab524b9a8a3bbc6ec8b439e8e3d2c5a15249906a2292923cf3d23c21fc2908c1d10fed33fe1218327040d33ee1938d0a834305cc0d04833909620ca678c5cf20dd33be9088d93013e37625ffc0eb00451d4618e81ef20dd06863a881a0887f10fc67b8cff19e233ec2c68cef093e2ffa922c44d088a1bd42fc86caa487180c20952418dc61b9c76b5227889a11143ad87590da11d461678527089a0a44149801901da083a0d0d2270a4e148422680ed052a0a4c18e81ef059a06841ab906f0f4a155c39f81c91fc51c2e4898751079247a43858874a47f170c59a523d88a63b2a91dc4211d8148e620c842719b9482e211920aa413024c6724c01a412300277ccdc51df2027c6be4cc58496090c66252378de2474a8b6c73122d948d631c8623182948ce31086370c762d92918c771086a1472917c44d088a48b63ad87590d8d48ae20c841d1d9d48a664a8ced23a9489e0ed85270a4a478491052258052488e01d8058a443113403880130529487e025840ea42348446ec521d88920d2c0278f1ea437114c6c4521988a6373a908cd931dde48446a24ef99d2a30846954cef882e106c67d4ced99de33b420e842119e533b66778ef9085233b2677c419084e108c6775217882e31ea90ac09f1841484e04f921182aa3082907c2fb23363d32610d0f7183f3d147e24c1d9fe6406418e906e95272a4c47b8c1b9836133c2648c1e9837307426d8c2091ef138447b84d5183548363218f4ea41710647615209a412482c31d862d16b9482e9048b670c6a30aa904c6370c7a18c45ad5207a0e601b2601c093087130066008c03181618cc60b4c038c5e18e46064c0196722cec3158b349663185421e827b180630043198b309fcf1eec7f3520582f215ea901c0490935480614a829107aa0b241ac51ff807e10028a7c2b7229d47f63c4838ea39305248e48144a3f7059c5a651f9893e47de01f83fea3eb19dc14a51f3807a0ffa40ec0f9029e027c05c881d1e96452a8f8c00f22ad47be3968760a3db08dc30651eb8a5a051a118c0231e3e08c41ac4f6588d613cc25d47878e461c6c11b8f648f0b1e143c3844ea3d30f243d851e785620a1a8f2c433008a2a428f1c1730aa147861e6904ea3bf1df43d851dd8e8e1e248278b47067e0f547be8f82a3b7131c47051d989b21d928ebc7471fa90e3e09d838ea3ab475459d8b370c322cd28ead1d50c66189c60451d5982a187460651d38ce21a6a8e8c52108ba113a8e7c6f308c21b2a8e6c7890529472e2d491a4a2b7456c7fd51c987ae23528e3c521233d47162268698a387059c8e0c5270aa146fe2cf909aa37b02745a6510b804e442a8ddc487091643ba8dcc1691ff546de1c091b58a4e052208fc11f021e0d6284dc45d2135) (ReplayFast.packedGroup 6 0xbf47258e6f047a079c33e8213042e0a443a586bd0d760b3492981a300e601c40a6817502da0ccc6ec8cef0686494429081970b0a15fa582ced71fe23bdc381928b24a60ffc6748433160a024c70a4b059fe23a641ff8ce90112351415b80450da62c147a5887b00f21ab40c185e7232e3bba582c3ff19d200b40d18ff11d3202246a282b7008a1b4c433883b07ca0bf411e806d00e203d40ba8b04a5173b5c77b8ecb25124a2c6a2528d854a4122945c3ff19d2024c70a802d007e3fc474c82b700ee204c41884511dd201c40a6817502da364c6ec809f02fa04ca582ce1507fe33a40168ff11d322c141f281b502fa455c6ec528987fe4a1e0448ce8a50b18442e3527f83c23d522d2c1e105110ffe0288ff107fe169404d5035854a45d2597c0f90482015231fcff71cdd17ee83f82b7204d16961ff8d4500763fc474c86d31dae17ec2d2907f00ee441477b82ad1cde19f47bd8e4b048200a45978b3100b116962fd83ff1a8a3b5c2d28dd902ca1b4c7a5889f08ce2cbc31f45fb87fe351476b85a51bb2059401d927f0bf605e403a863f1fe23a641529034a4ff16946ec852724a517ee76b84271de6106c7658051166e10542d28dd902ca325c64c8145028e005c05585af08a23ba42a985510f4a1e243f0872703b617ec27984108c7f404c72545a59fe23a641ff8d450da649fc6c9809f02aa18fc70a8ed7250a204c7a5805d1062227c7e28eef0b4a119c59784511c963ba4676c0350c8f05cc03845a59dae009c0288415166e106c21385a51d963bcc22b84ad081633b432380f5213e1452942c3ff1a8a3b5c7f88e9920fe14947d18ef71dde05e444692528c7f05540be83e501f218fa93fd17f250540d640a8809103221bc01d8ff11d321b4c120802905f2016415b8427206a3bda937c2af220a409e8cd82f8912b1c9c81083f923a118fe0da91271f450ffe7f88e990116385431f814d07fe16143698ed707ca49bc7748175112a364c23380f9204d49ee0458e14a407112c36848a5831a029489d489580a216a459b463f80e200d431f4137870204da1ffd28307fe02040bc808b1c2a18fc01a8ff11d3201c40a6817502da364c6ec83e501f2027c0da883d106204c41c08385210a39ba1ffc08b1c2a3b5c31f803500a23fc474c86d324de3ba4038814d02ea05b46c98dd907ca03e41ff81bd107a400441888a5226e119c777841b166e225476543ff9dae3fc42cc85911dc23bbc44a91c71d96127401e841b07fe427488550358dea3bca44ac45f0092021c256915d08261ae438147af87ea480a355c5ed0562225231fc08b1c2a4a0c72580291fe23a6412086d31dae18fc765803d083601644038805101220c444788a323e6119c24e85850b3216447708eef2086471c93f8d928c7f3b5c941927b1fe23a64725824100a21b4c22d8049081e1aac31f8ee1166e04042cc8b33151a08bc1bc82748d573b5c02885850b522cdc59890348c7f3b5c02483f524f6126c777859108b6103425584c1093a103c2f392831fe23a6472582410da618fc2b18179010e4a1415686b910ce3bdc43d86ac8c7f3b5c2f3853524f63fc474c8e4b04821b4c64b8c99118e231446488a508ce109c7798a910c96191c2fd863f1dee2d4c5a786ab0e5a47bc3d788fb11a61e6c5aa87a50f3e1c9a942cff11d321b4c04382ad054a0be2941d26f1dd140d60288ee1166e40d2940c35304e949ee7258ff11d32090420a927b1dae2cbc9408d44965f3fc474c85850052090401d83c100b211444028ee91e96223c83f91051dee39bc33e92831dde15740c291f71bb23b2c2938b2ea507148422e91d1212e0fd476552818b0a10540458e150b3216442cb8ee11dde3ba422f85212086364c07c805b100e20c493f91c71ffa13bc3e3854ea4ff05e40c78dd92127053c849527ba4f6392a93ec36f065d49ee20a80291fe23a6412086d31dae119c451880900b200ec6a2808b1c2a0a941208467114e21bc8ba4ff19fe23b5c04a8ce9084e1c0477952799dde422e22b908aa4db49b403b5277895a2f2a93ac3850511496e01f90029fe33b5c92d86d3192e326404b8e15012a33a47f8845108ce3ba42c285910b323bbc77085210e02410c21d8d9307ea115c256844f0af21e2c3e3854f0aa6122c243816d0e4e37642dc914d082601246a24ff1812e3fc470a5273813e01744188881016e04c40d383b4a4e33f845a6525b9dae1b4c04b8e15011a02546a28ce91fe211442338ee90b2216647778ee10e021be48218ef31dee364c8a8914d1d9637641fa91f109353fc60468d45113e228c7a58809012a33a401d8fa3223a442c0bc817d24b63bbc6c98ff11bb149be2288ed6a4b700ec885925aa073003c81c526d90322324357526b8032177c207510d8052443244ac895080149a601883eea4cf1ab4431c86311d54996022840ea4c716d430552619196206c03a525f852239ba92dcd9302fa496a92ecd93229a376292dc1691bb1495e0be81349eeb00f42108f75213a400a929c4511dd149460be91490371491e1b6832ea48b057c80f523584b60794109522f8bb6174c393522985723f42913c35f062148860c183c0a40b11840248603081d47060e99012a34b1b9c233517b8bae42a286dc03f1e96223c86d8076a2eb0f9417f5123a3f200fc8bd8896a1fb21e47a5858b223a))) (q (q (ReplayFast.packedGroup 6 0x4a74069501d82a203e4193901ca05b05449cd902d26c5438604e90e0a05f06048179136a76f1d2424953b58c86104a9d9c10101f2366a9d8c49f14094cfe07d933ea75f16a42a953ada00221b29ccc48927314eae24e91f2a7530ab436448958f3e1e9444a47918f220e429d3c1810ac94e9620985fd08814e8e2a793a189e21fb29cfc60908254e760a8939b870a4c4a9ccc0a722294e269c48440a72f07a42df5395870a04d235fc3f50d7d4e4e1f29382a7230ac4999538f8952426a55ec38502a22af29c6c7a50a9d4e2e0a881bca33314848cc5389895a104a9c3c5fd08254e1601a83eea7070ac414d82fa8d7f1afc8e848db91b624029c0c4690e1d4dfe217840ea6fb0e141434de7806210d46f3537b869e0d4c16b53798152008a9bbcf970ec54dd67cb8252a6e70c6418e8218a6e317b4993536f8f76168c3fa536d853645d29b5c26904b60d629b4c38105154d9e21a8f80a6cb03941ac504985524122051c10b014603ca9b1c18126b13afe37086d71d7d3c9e36f86e71e4d4d862c88e268c0310cc4838601081d4cce14d9332a6bf1664233535d8aee1fc299dc03104d24cea9adc01d04254d660a8901e832b06549abc2d31e614d561ee83cf0fe14c7622d931ca6a73e2c01153518ffe213c8d082eb211d4d3e0b69012a66b4cd4347534d801602f29a5c01702da01f45a6532ba65616a43cf87a51f5630729a4c0e501522d329a3c7bb0b4615fa9a2c7710cd54ace13085ff0cd9471e29090430b3a117c01a81e720264d148e3857f256612a479e80ad208e112c147807f00454d160f380811ef60a3c340838ea07f1eec81f421d84ba08729a1c0a902954d060b685270aa94cfe0ad81bca67b17fc7a8533b8656084a417c0f9226e053c04f882ea6730a6c0a8838523ce41a498953378302158a99ac2ff11ba21a2999c3e5070a0bec9488866a66302940b480d0a65f05b4996c527028d4cae0b693298b52473a981c52d26054c9e15886aca64b0f441f9532390f6219a837d1cf0f4a41ba8e7c5530aae122c83751398ce2473a452c527114908461089138a19b00448665321a61e052405590eea63f113434d531d8eb61d740248412a63713c42358492a6331d6c20944b988d612e298bc697089a153a98ac6fd20f94c4e0c08134a623165c2c88e84a61f0c7c18d8148a61b05e43d68564a617079c98450c98a624322984c29521460a42983c44d0d3922967fa816b11494c1600a802104254c0e052814aa603111c34e52ff8e963e0a97ec7130e3e178297dc75d01de0d628d8c75b2361473e2fe91cea5f31a642f092f78e861a6a97ac677052a4bb487252f38e86178292bc0e5024d33fe0158cfea263054c89850a1889a4282897c2b9225d48ce01f9080a2c7115c8b146bf88ae1afa094c15324ad044e0948112821f107c087481d804e207221fd233087d23de07a88f6a43b0d2490e41098b5a04228e7c2c5239d476639791d891e3130c47842278c2e089a91ac03124694bc61e187b28f030f1c3c052278e62489a921c459248544562949114a5df055c80852ed8cee411a887c67f221d3d960738f648ba319e42e84f8b8eba3e2a975c4470d354ba687b8f4502714b9e3fc880500b141d683a8214a5cb149c0b38552a5c70f3c16e52e18cee1a6a96fc17902954b763fe8814a5b71d2c2ee449b87ea126a7d2cfa50d8d4a6e018929aa5b300b403852d781f202da96ac42520e13fd60b58ff4a5a73dcc1444317862e0c543fc4401883610028a2c52122894b468a1806c8d77046435d52cf8b3203ec0db52cd8b324692965c457089d4b260608022a58f19dc34c515f8092457a962c03b22394b0e024915ca01b0fdc8065137829e44da8c6c16923194b0607c911f829e447a95fd0db10094af633e86f71edd46ce29691b2828303e452d40ed828203b295dc241007600a495c8058960b060c2c58b04a4e305b493852b9900a4ade7a59104a257106480146cf830644aa364c6cf088e1b2295ac0a5028541e61fa804d20f14ace257857aa5630b047fb48f18aba2382065c74d01964502113c2270d4a23c2957c72d0c664ab61b3876289030da424052ab86ce18e43b4528b878e4a2a954c5a9091a153a953c06504f54a9647786e8a5471cac31c8762a5430884127529f86d64a763a38f829caf1cc472b529b84ca085a94cc91323bd1ece3be87b2a52f0f54366529582a64942949c64d0d8d4a467b98286a25f44bc83d47818f021eca947c6f323a50cd61b6874b041a0cd2945c7810abe1eca930c74124c14a261b88332a4c30dc43bc524b86e21d047c151958e9a03347ca511787ea0fdc575505786ea073c82b4ff19ebe00fc7df9002960b49842b146bb805e465488b43ffa5060ffc674802d22ae4a2c1ff8ce91dae4a0c0498e15251235146ec817d0d762c147f88e990da60f940a89197055e39bc33e895d23a23bbc92585911076407a945c3ff19d24a0c0498e15251235146ec817d0d762c147f88e990da6066422e852107ca465c15682af1cde19f480580210521465e03c919b05f51aee1ff8ce90d7633be0448d448d772c147f88e990d760ab41578e6f0cfa3dec1528e4a8d773b5c58283ff19d21aec4338f4b00f205e42288ee90126223470a81831ddd1aee1ff8ce9012638541ff8ce9005a2c1476b8ff11d321b4c1f2928d0536) (ReplayFast.packedGroup 6 0x31be22e9346815b11cc07580ac98c700e463f4c5388a604ba61fc04908b6103a097cc97007204bc04b8c6e825f04bc170803918a6024c0458c37063a30fc632803b055e441462bcf43211d0c761a4833d16220c742eb827a98a747d46368097053631ba625c45d202d312613385d704290c7618e8319202601bc10d4b11863a0c6401a8212961f19c48e84b0d884a009c07e8fd09597109c4304a77864e2c3a537cf5505621fe67ff82f8868f3fb4233431fa3360bda0a0c03b220900e601c924d025f47d4636403998ae29dc17083470072022419e83f305c20d2413f834705aa30fc14d83e5290101f618d831f02864c3c03e84491e3d00e653b82e10136312418e831f249a47d40a08c4b004601fc03e8c65189229dc92691f5063a0c7c62580230072012461b923b28fe0cf41a482e104ea090402c8807100a21246368299161a2b2c18e831f249a47d40388c4b0046012419e834914ee0b84624827528fe2c5421d831b162200e41a3834b03c2468415887f90b8204bc8548c53269605a45374c4b867a0d2453b82e1189209d461b8c4b18ca0a646364c4b92f209046324141806601bc53b8c4906960cf4091834905c209d462b8c65186e3114120814101f2322452d9475029e312a624c03506320c74109821b06920cf453b82e104f6175c9264c3d829e4b3a0a0c15d028129be228834b067a048c6318c49187a03e453754838836442aa40c2af16dd51f68cd904894ef29dc92650d980564362a3cc02d2119485e90b8c8294ef51f462b8a7718dd493e193829f170529de04a8c3728f2114420a809523ea0cf41a5831918da493c64486fd22fe51c4622812318ca0c9c14f80f914ed51e604a8c3f186e00eca3c8fa308a22054644880922fe442c622547986360c7c0bc817d0306312ca3c8c8ca3eb0c7418d91f4a8ff30dc20d8c7aa8fb0234637547b858a118433886f30d95423618e831f07ea4232a3ac16d28e951e6296814aa8ef027c89854758a4e4c3a876d0ed0f521a7aa39c5d521ad51c613385d7262a085433787a9251151be2129052a8db33842118ce6a8d7109c2128edea7cf091c02d53538092116c1fa844127ce49ac9a95469881e3cac2095467907606daa32c3851cc945be8b780b88b7316e430654638e961c9a84fc09d213d51862558476a8bf114c70a4cf18baa33c2a2ec41719c109f613e92630bbe085aa2dc8d70b9551662288e0ea8af1144671545591f61d82a29c41b197516960f085a4a8a31fac3f0854e88ef02ac23b519f8a5a063c8cf544f8dfe4c5aa26c0ab22294c5e2d487a7262e46ec34b544b8f4e1a7aa11c181284644da384c8d30b8e1c243cd485d88be3ada3fec3410c25169604f83850ffa21742d25449853e49d2a23c029048e3dd2a22c00b0515510e22a8ed0a8830d9c127543f88aa3b6aa1ec4551c8950ee3a38336821f043c66f54399062424a41cc839226d50de2298ed89e0b114c2288f04a86b1144760525388a6494aa19c4551dad50c622983fea85f216c847542d9de61154773533788a63b52465c6ff258d20e699b88391195499e933908ea1bf111c86f542b933207e44d354298056056ca1445938b32164c7075429864e02da86cc3270409230e424883c9183163c24f8181266e054446088c31062224c86c8132a84f0a8c9fb5425a0d204c297cc3f908964be2a11c83111821592a10c69b0d3e19cc2f0541f81ca43aaa0ec5e10e961d245e3541b86ea049a60bc43f182e304c3138b38a83300ec8855193a326052223bc48708ed098e29093ee84b3098c12c8358a1b3001c86c54178156125a118c231046a0d62a0ac30f05bf0d0416f51cda39a4c22a09c17d27290b7e19f82dea4eb078493a4d138302344aa08c2ad211d503e219840ca81b1e74393540b8dfa42baa04c2ad047a0c3aa03c1831ed54ea62f393a8a80b0f4c36654039e860a1aa00c3d702894f5e18f93d6a7ff1d6c3ab866c952310d454853fd86320c741094f6f8cfa3dba9fdcf4d0d4a47fa1ddc79707754f2618c93c8a7f30b0481e533d808e4cf29fbc3850512002c09853f581ca048a9f9c533089d2f161b38bc498ab0d343094c5398a631541ac51418e964502934c045082109961329268a7d730d425a8412a7bf13843b34fd380763f4a9cdc11502e212349cd93dea43f1d5c3ac87f48ee71cfc28585e484df1c0422c85fd0ee6487c9f5826e8ee71c043b953f18ee242e29f7c4ad08ae15ea9f6d3e90e8619ba548c7710cdd1dce22c85fd152219b490f804d0ee60d649f5c2c30f7a1b229f4c66f0cda16d42f152bd88b217f495e4fab89163eaa9f3c04908194f961368031086623a4060806ca5230e1494853e384563f629f0c1191bcd4cb63b885af0fe9059e0b3932c8e1f0efc38753df8b5612342ab53dd822a16ac0b8855703b64a7c069476f822a12343b753db84963dd278ec6d90dc63c729ecc3f903d2008a9ebc31901a94f562d184af24614f4e167820ea7a31d0c2f153cf92221ec29e6c119091a147a9b7c6f50ee24dba9e5c68105214f261b583588eef1ddc28e53c781fa055c05c421d8bb208729e2c38523cd4f0e25d85828afb1d743ac857ca7830aa43cc868e8edf05c4068421d86b208743b78666a6ff116c9bf53bf83ce0a5a9dec7210f8509de1158276a777098421a906b25f64ee63ab851ca737)) (q (ReplayFast.packedGroup 6 0x65a5aec1cf018a048a4f3c4590d9a1134869902086530ca44f38c150c56304a5acc5c1236641ca116cb5923a908a61b78f830e2a49f492592ff0c2a011c11483091e66183c30683f51e5a52fc1168407061a30025accb590c3618d43188b6496b32d64312862916b92d665ac863d18512b265648c09184e18dc6144c098c4a18846154ac9981a302430f8c0a93cf18b43188c3084530dbc93e80c101924a7c92592ff008e279c11494c91e652afe8c9814295572b2455f83a11555532611994ee93cf0c2418690732366279c4d383a1148946ce319862b131d41ce4c88a4f0c5e290a799c30d04cb53247998c2b299630a212fc36f1ff5011e1e6826524fa0dbc7c1871127921c4c1c681eb04be011c7fdc1d507e5097e1b7831907ea30d41164047879a0dbc1328f830e224f24389838d03d60af48f0927d0632011c12f91b3025641cca78453d8a7a14ec50b425fa79207ac0ea80c506de0c640959073012208b40cf84491ff5011e1e6836f04ca3e0c38893c90e260e340f582bd23c249f408a825f008e0a42a77c2390459011e062844b089a08b4023819f1ff5097e1e6826524fa0dbc7c1871127921c4c1c681eb057a4784062924b25fe14b47fd94ef04be1c04333823929e308b42258290a9df168c93e929f2496032c18687ed0aee145408c843aa9db510439594ec84cb0dbc1e681d507e6099480954ed9f2e1d82a75c30507e553a61f9830920e909961b78fd5018a1c4c3a5812304ca0e32a73c78923c15396a718e9b0dae3a3aa71c6e50db23b62964cf2b081e12fa116c0c9259108a61168228a5f708ac04092faa5030de47d6806525014f1e013847d278d53863b8866c9f973f2c2bc5467829e05f45a19466a9bf19ec2274b21881610342da82390e4e42d4298867b16414fbe45184668eef12742f39268831712b424d93ef03161ddaa6ec03b1609536e0b991ac81b300fc06c4e558ce205b429386f322ae3f8434d801320ba47223bbce55186a047c3bb54d9830645ca796c2c11e59535e2e681f3065d53563a485e0845308a401154d38b6e008aa68c72d0c561d8aa67c1bd107a22ec29f54618df62a429fbc6fb19f93da611582dc979711847b445578f4e155a0cec59d0a4212b424d93ef1796012c0ce4eb38f7e0f6c2bf4e378cee0a4a67eccfd21de1e8c2ea869e99fb1a6434d85d50b9e5032103c02900a907fe103800503fd33563c993089987335471b94611985335666a8eb3048233f266ac243048e335293ac83110b64fda41bd39d106e1ffc93a54cd87ea10f2a63c3851cd11c96392871f0a654fce6d983851bfd16f638994c683e300840f887250e3e16f49f9457181ca15c40cd54cb8c462d72a64d4c929962d6c30c8b62a99718cc3138c26a99318e430f862b16b1193e3278fb4a98f1c7c2f144bd8d423cd2204cf8b0046102407884bca98b1a9ca61c7b10dd653064778918a97f08cc2dd81f0a97b0d3419f8274a9770abc62bd1050532315aa5cc18507811aae36e86aaa96f05a480953ab8af6223c9d554b58a5a4fba892d125108d0b4e2459144841f0b4c10754b388de11b40a44f7f84420b8c7bf54a98e3e1c8425f83530c25409e1b6929c976308ac8134bab8c5647ba5d3c4ff0bc92b9e0ec83f295bb2b745d38adf0ac22ec256ecbab15ba156c5734bab8aba157c5d552e7807a106c973546da02605cc04d4f57805209047ab546b848251861258e48a26706048994aff84962bfa9eed46b28d94cf612e933c9e3b1b9478e5361891a4f72793c6e51e4d3afe3728ebe905f009c4174c1b83464d8247bc8f7183549fe2d094a8a2b70a6493f41e98ba607a239cc0a522b50c4639c831088ef148c23b537f8a5e5182051c04101454c6e024937ea5471cfc98d513d86ce4a8a2b6c0ef0ad903ae075913c98bb00e462e4ca9825e32a2126c4590499459e22b9166a4e7056c9395185806e46128b0c44d22c152c607c915482af027c0ab8c20952f107c54b54af90ce0be220ec41d1fe152b607c909ca9571ed4363535185324d42637c52d031e31baa54c52123c546e60bc91b8a94f0ab47bd5303807e1eec22e80d98d9a1b1c15685e701b144ce89b8591029e03e48994601808a18027f3c45d1fcd06460c88387260551ce014824100b14c3e2e7947283d307a4301930ea94b431c854522584824892a51cf55000a21daa50c42f04dd3d4e0148f5324452bfe373842702022bfc9af549f854e0802537c6dd14dd50e62238696a09750e44094b95a096205a2b6c56d09712e4e5c98b9f098e2e52a4ecfbf23ed526e44791f6a933371474a81851a55525e16c83d505294bee1ed82dca04f0f6c97d489b9136240a181d02700ed09de1818276863f0abc18f9104a2ab05748aa509d83063f4a84cc41f007a2a5c84e90709e8b061484c8f451ed5525636082370b7143c63d390f0a927105c89153af8f4e4ebaa48c45d0f761b42a47c6df272152367f08144a59714b41fa92caa9173d0c14554898b324942a43c86f05f5521603c8f4502614e8e0c491fa912b167c290909b0f7612a444a93a2a30714a4295844d08ba1eec37892370d321b1c3d19182a90308cc2dd860e86230d7405a8310a68f4bac366530f8ce616fa7e1c52121363f0c44652cf8dbe3d74926d09108cd48ee3d392369fff05bc04d4fed807605f489880031fa5) (q (ReplayFast.packedGroup 6 0x31fa581cc5318e52bee15b830295e3314c6264aefa85e21a2574c62514852b961fc844b0bc2178c37d8ad295c30fdc2a9849895b71e548064ad38d36178a568d29911f12b3e3a585e2959b19c49a34ac9969215845ab425b8062096a132d23904c92abe2248022955719bc79f8664919b3b7c76a84171d91096e12d81e48857112c34e40c1a6024c1c2bf404786de0304023834d1ff50fae2af83cb0f650a064a4802284bf110c90142518d4e47a20e7c68729821ba202fc4d91855011e02f825f07a22d9c60480c1008e032c1b783eb0a6a2b240e791d71faa031455787170e521d043a5927d1e7601440f984c10b52451489a8fad0fda11349c280890d3a019c28a84bf07f62b341408ad104a22b3c21588cd15562eca466cb6516fe0b8c5848d3302fa381a215cbdd177a0e845bb425195b62b4c1288be1177e0e845bd425184a22464466859b08562d9458582e31f8d10ae5c68ae525162eda128c22110aa226412882e308562e7a56dc7611202226421587611202215456d836704a608845b88bb907422f4256dcafb16292b465688adb0c6218cc59e8b2507422c5256dcad30c6a2fac60c83a1173d2b4e58e8b2b07422da2568cacf15a218f45d98c2d07422fc2568cc0f17d20e845cc4acf96be2ca41d08b1885032b441404acd959a2b3c568cb7315a230146114ad18c6218d45a94acf95a62b3c2af8ad1162e18c43198b3e95a32ba4608863d16c12b3e5678ae9160618f45684acf962e18c43198ace95a72bbc569855f15b618c45704ad3963e18cc5da4acd87f60a045668aef0ec2240444c8ad295df2b942af8bb695a70fec569855f08562e82569c3fb08562b6a566caef15a62c5c3b08b7f12022264593855f159a0e845784b2788562f4a58bcb0b0abe2c5c6194b0b96162c5e34683fe95a72bec8f78ad30abe2daa57dc90111ae226457d868d29ad2bee2158b3c95df2ba45778b7f16be0e845944aef95de157c5ef4ae99612157c617428195d20a046118b4f16fe2f52140cafb17b22fbc5a98c2505020b8c3468e6095f71d84480885515f62c5c5aa83a1164d2c5e1b38f7e95f72eec1d08bda95d32dd458b8baf175a08841b39375255d2b3657d8ae9159a2dfe171822896e72f9c60383a1172d2b261f5917f1591192e31c92ac87d72dcc18c825f06a20fac02f864b18152dce02f831904be0d441f5864b1593404c93e4aab84421d841b393748c9703140bb405f84be0f44023805f089a051c0a581cf1faa03143a5927d1f5a433202fc25f07a22d9c60480c1008e032c1f0836f0c96073c8eb8fd5018a2abc09387170e2a1d043a5927d277e2b243f68fad00be2aac5b994b51e621a745be8ba31e4a355c75a8b7f1d112e8e77284531d5239f45bf8d4e96e7019c116405f80ce017a095cf1708a23c8a02fcaab277e07cc01885150112017c86682170d3a052c222852d097e4b242f3942d1e5e1b4c260812b16e62df46ac8c171a512df622a83fe96e734dc22a8d30825730a45b98b7d174604ac22a8e609747162c2c48e04825704ac15183fe82572dd458b8ba302562eba5bece071d76397c75c8eab0b2e0ae41518b7496e730c46db829b055e2dcc5be853716e936de2288e7e98632dfc22884551d012dfe14d82af15aa2dfc2af8b7498530ffc5aec4531da12b26325836f018a073c0938fd50e961d048eb87eb0a1e16a434b8fad0cde3004a16422d8c2a183c116464b95921fac3254aa59c1e1644768464b96ba2b24023825f07a2051c2228143002e0dbc95a83330e9602ac8f580c118524b243258aa498571d8448887808c970dbc32592a698530dbc1998741019614540ea812696bb011c12f83d106de4ad40338b5c95932d9c023825f07a2051c2228143002e0dbc95a83330e961d0438a85271f1e3024366869703aa049c3f6850f09f210343098665285a0ca61948ac8984f389c60d858d1c49305660a8e0f02a2374a60bd32726464e0a60ac15f02b236ca5e2c2af26652f060b081591ac1097e060825e96cf03041b783cf1ff507162dd85df085e184a0cdc1c507a2066a558c2b915612d966fa82a31b852ab60268459273d03060608aac96bb075409140c18182019c557c36f16b92ab68098c0b24f92aae293854e954b4ad40a190cd24f907960f2821691c311242a840c1861a0302114c221178904ae110944106ce1cbc5e040c196ce49f48bf80c08193158447040c182561d2c5b3927d018a03043a087470192011c0ea83090cde39245528229256a02345b24aa58d3e2aac5528aaf155a1a1c7794aa583ee2a943448ef2981b4f7476a4b6782560cb41b781d5012a048a5b1c7570eb21fb24f3c5d70cdd08a61148db702b238aa479cf97288109966738ec908363b52095c36f02563e0a114c15f02a237ca064c22901921d04095cfd5202503261b7830903aa0c34064833302461d2c0338c0081932d8c1868309045218541968b6700ce10ec0648309061a032c30a8229060a2d8c1968b670256030413285dd0e3a0c6483c8864825707541b7806702560cb406080c906321d6c479821703ca52042ef8c0913cd2d9e30a8c0111e610fa5b1c30d06de30341998f8f0e961a7a21fcb67182e10fc312863d16c530360628c0b819201c25b2c3d116c930263ac83d3279130165a7863d18092d9e60b843f186218a45b34b65957e) (ReplayFast.packedGroup 6 0x23faa81cb09201954061d289d8a5b70fe496d465387f21cf432985dc93d70e544f554ff87ea19742868436a9fb276c1d189aea9f70ff452354f9811a3512884c295221153de1fc81f503ee276c5678a44a9eb0bcc3448e98a9bf1a24a6f54f387f217742f18659260925161ca8944a9e30ec44eb5203804200543a1920292c7382ca328962a80b112c22183cf280953be3459282a9bf07ec72554d78d0e269aa69c089195d532e00a94ca8d6b0fe41fa86b4a36729043468a5096b32d648d954d188a23912a65c1d100e1355e00d84431aae26d2a64c089198d53060448cc0a94f0fe41fa86b91e695196a328dcea85750ac0fa81f713a53e1e00a801b1f0d513e3a28492a897131c5124b4986d22d226abc0871811197e225865f0cb21a5a604cd572896302415c8e58a89734941588d2aa35b512c8d689df0746272aa25d1ad1335353e322869692f727341d7899c84bf263422580210036110c1e783d307a20f344bd899504be021c14b86a91a9d50be1fc8021002a0fd45248a43135a182c7da86b91322085c4e281f705c638c235ac6b50c1518d631a863d148550b61fc83f5147e3ed44c55377949218ac51f5223a4464ddc52754278c462602a07c6170c3a263a9bcc7590f064032574d37915d228229bcc61b26f10d764e98a191262289c1ae8829816a20a2314c6270c52283a9fdc537129d4d169a2899ea7cf0fd4034843aa7bf0fd463e85ed193d4f261fa8e9b0bda3a329e3ca55075627f29dcc73d0bc14e7e04a843aa6f3186450753778c4e263a9b2c73d0d2d4d1e507863913054d164d6862513514c964d689a90c4e25e2991c30705214b9e225869aa593338c95ac3f51da2106c76252a782263374670841719bd4a86418885b284d4a6694c84e3099628b294cca0f099a2812945ca0f251213345758a04a51324a42738a0ea4cf0a9c4d345838892110c2bf92670b0549f68b4896d03662592933c4f9222d0cee19d85f6a47325441fe894ca46b3d2c44793faa447187c3118990a40f08bc30952038e8e08628f5c2f305de283432d898ea3ab27341cf89dea36729044c58639148546b68d6899d073a27328d6c397072a26628c9c927072e24828b4c1a9034e27d24b1c96313ca06a4492512ba24e26644ed83a11395449e893899b075e27aa893c39d073e26ba869c75b06a20d543ac82d50da142fe00a8070a14b260483ac2f1133941ce22590a484af0d9c12b503d93c20e544e7501783c23fee12092e69fab281c26184db1f8f281488b89289f1b1cbc3b04f7f942e287c7bcc3f707ea139c266892b15d628527a8c7430bb93cce22f852b29bd3cbe06f836909aa3e6c3b24f2598363c2c2c58f0c9e470114a074ebb8b0615fc27684ba9d73117437a87bb20793ad629391009d531d244d04e89807e060c03a8e81a24e407a73ec54f019a154a730c341066648d272fc5af0fba075428c4e2b98523d3c3634e078eb61d5c21f4e058a5248ba6f9d3dd1b87337c2148ece9ab33eac88a4d579d36353e6048d469a6f1d5c28a4d3387f2534a0e0c3d103820fca698c35f29a132861e7830518e7075480447ab8f121eaa12bd37704ad0106020937898a70da47cd8b3e989b190c931491b86ea0f3c48d835901ce160a59fc72f27bd20a62348b3f1052120a083c369020d30ce044819698630b8c9504c2f8a42154a55ccc3508252ade55c83fd156d1d9e27381070ecd30b683584bb086a481a3b3c4e70ecd30ae7e4932498531b1c11b86cc984b520430783f90045308e1ac82591ea208cc1094c198ce21bbc363419b81ca066a60bc6fb2895304637d879d0d2d303e3d386ff289e1a6c98f85db21de121c8e545c98b921c142e64c0b83064672604c2af056e39c2603c75d277130165f48bca97ff43c437d8cf123592fc637791d288171d743ad840a831716ac290818a97df19f4a534beb86860cfc0cf4be98a4611149874b7383ce2dcc9c24be7889600841488305079e0fcc5ef8341246e0b725f0c44b07f20fdc22185d90c8652ac3934bdf8f3a1e8c80642c783d60b1c8654bdda97a419a5edc67708c20b3c86582930032008404380ed0b012f6633b869d006a404c7be92ed03ce4e141659187043605a41b68f9096d70a645b54bd3848200a45b04bd1884e4f9a5dfc34d067e09ea110c22105d651025dec0e725912ee61e8819e8f6713243d94bb78cee1a720cec19d23e245725dac09f278d2bee36e8afa97670ab43d686cc975f0114219806c975b437c2c04ba3854e09045af4ba188e215cc2994b9fa39a1a6a5ccc16923112e3660f852496f714940c2809f22d10e261c4904696cf2d9c91140a381e2028a5bbc83102692dce85f821a8c1319dc9768f7d0bae0f548c3869c881300b4204404d809a18242074b6b8562499a5b4c43526892d9e408807696cb1bec86e47f98ff2456a5b0c03b244620447ae4b5f8db217ea5abc44115f12d5622e86f1202d22be39784c7019222bc3b240e987b603a248dc3db26c922ce1b8874120ea492a3d9c561079603243d988b312352d4e3a09288969f04ec0408198871704ec1c54b498e5a13a43b340f181e22ffa59fc0df0992041259ec0df08d202d42538f8d02092cae27f8f7896530a6c8f34b278d0a2c960978c7e963f15242494b1da8f2328258cc1d107e52c5e2e090d8961700fc8954b0998a6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c00f81a3036206ac140896707be03941cd89e10f1e04ec1c9819701020a421f3c9ef140e389401080150036007c3f883e7036206ac0d9828112ce24a48eb903c87cf284c1e18a07141e0d9458483e7111223f48ec8a03222e1292712cfc713dd233e01080150036007c0d181b103560a044b380c701ca3eb4aaf89828b37283c4f78a070f8e28443958449004200541fb801b003e0fd449492890366549c48188cf23b6280c2a7851f0a6e0eb42cd8e25050215640df890d12ce157450251db93de1f1c50883f907ee0e9c1cd89cf13c21d347c240c993de3f1c3f88a0714263f1c5078365161211241fb844307ea0f942529117140613648ec88f905b6476c8eb89cf072a27848fe857f12ce24340648a04a3b7008400a801b003e0a041d4899ea22f008400a801b003e554c0658281074a273a252ca0f06ca281c1fc8021002a0fdc00d801f12524a248ed8745094a301c393878913c20e541cc89cf222e0a02252ca13140e0fdca968497140a02bc2ad80df094a040a8edc929141e284c5038a030a3e1204a9688f9140a0b6c2ad80df23b53f1e3ec8fc6aadb259ca948a04aacb0fe41fa86a10d463cd45054c7787f20fdc1fa8343068212fc3dd861283b3283c5068a130c3e31dc4f7830903b21f8c1b98a110e561d8c47c89131fae26dc1e783f298ef112c1fc83f707c21fbcab589e106361e24ab289cf0e8e0db494e8c770e4e0c041a88f7b11a931de5068a0f0c3e0fe41fb874706da4a74393899f041a0d5c1a882f3155631daab5c397133d187e1fc83f50c2a187c7da8a0aaad31d2c1068ae4aacf1a2c4cf55658746267a0d6c021002a006c00f8547289e141449481ad034e0a044b39117207b47f481e55638fd61f7cab0c9ef1f8f3f1c50849158e560fe41fb8915122e234c47e8765098e280c3a48493153614d4342879aaabf0bbc4cf4fc78756267a58fc3f70e922c7a263c4c709c23f1aa80d50112a9557634a86550bb9183e1fc83f50c1d556e18c87470e4d55662a3944e93a71a244e9554d93b20e8c4d649ed93da0e5c4d8544b87860efc4f648af86ca22ba88bc0cd2a99136626084db1ef2445c26c944a93c727944f1855b13d9555e4f9855b1401513e1fb944e9f4f00541fb801f09323e9c2495555868a0d441f95553818e55463a2954caa9f1d149bc554d87ee153424c5517847a008400a821307f207ec3a185e30d2a275c0fa89aa9e4f0fe41fa95370c153c763c4953c9e373c6ca8b8a529e371a9c3548a469d7f0d541a48bde9d7b3af47568f1d1e353af67938ebf1d79552e5218627147d55261fa86fb086d551e2ac855b2a5228a2aa2d3c91d2d18664c886191315550e1fb874d0925550651086871439544ea898992aa7f488c4c68a470c722922a9ec3cd071954eea9c81f913ae1a1c4ed553993261a1c4c755378896005400d8443003e0fd46148c250d8d4ee632b93b8aa6b187c4d64acf87f22b3aa99c44b07f2535c106874b15a5518e1fc83f70632518aa95c927139a27f44f9952b13e154c64ce83a713314756a8a91d4a40f1b7c903552f949e28ac49a89d72a5628729bbd377149e4ddc523861914814dde9bb86170c3e290a903d4e51d31196632c951a8e0f1c1c15b82b11a4d1c1e3838d2e98230fe41fa92068e0f0ae472e460f845e194430744a581be209c41682db120a1294383952689a7304450784d31459304626a84e91409136e7bc8c1109c2136c51c4c11898224bc6088936899354bc49684c9125554bea9784c9099e285aa97ca2509b62852a91c4c10fce1f54273d52d099b1334a918a2509ce28b2266c92f126e1334496552d88920fdc22183f5096e12ec077857eaa5702d47975127a24e2662a94c3f707ea03bc25f41c18892007c0a581c10291549e1b48764aa4b0da41b189fcaa4713542678a3889931324261892e919b0fd4466552185b20f54976551f9dea3b3420c8ed8aa3b2ba4a168a0b0c6229228f4c6a923d14d761fb83f501de12ec25f85a326b953369158ec080d7144c03594ccaa37112c1fc873d0d361772a6bd1b3135e535c4d551b3a3661a2c3448a44a687048c0bb80e526850e7e4f0839f139d2ee60728bb8aa331574518425586ce0952a8bc6a51499270635189c0aa2b0e9c7cbc39b1395095612a8f9722793e761b3913d04463e720e7c61507f20fd479a86410d4228240e787b0aa2725f41d38980a9e707dc4cf54c59482188c51f53b987f24ee29f5c3c929894f160f994f6a7770d2c9f54adb87a62b6a7eac73d29e53dfe2608fd49ef313047bf4c1189b23de25a7c67518212d2614d93c48d5706fc5a742218c720882210c4210d552cfe3188b4896570da459f437d86fa2caa0e2c2330389098e2ce8262a66300cc99852fb86024bea99ec2d12679013622c804c909709cc9dd40b1909602c22d2c29f0b49459e35f9166a8e31bf4a3853eb86864faa831d3ff20c5446e0ae911a9f87167c7e152d7804e4b5aa0ec5b728394f9602293e4a03b00a480e502f829e40ba995d47526554c86226932099ff0a9467f464f87f20fd4327551187ea143ca87c067087154361fa843683f750ac4c5897d03f625e2a85c1851b65253e0ec81d1129d2b6e225844906a20f3456d550587ee54122b8c3f707ea15ac27a84b6838f0f7c0e38570aa130fdc3a68498aa0f0ff451a55058a0a) (ReplayFast.packedGroup 6 0x476c1fb8709092e107c1948015003656142a38b09201a239c3cf806d142223fc06389cf076225228edc7090652112c1fa90c129e656148ed8b09201a3b2c7708ffd140a127c777859f1d7953ce194844b21823e5c38483f51612561c63e94f2ab0f0ca45849587089643047cb8709082e3204a7955878652112c8608f970e12321464194f3a01a1e7ca6b4ffd87ee110c1fa84b7097603bc3db8ffc8e13107c194844b07ee0fd43a287490e7e43043848631119a4a243378fc300ca12dc7cb90ff09a6513e2298ecea1ff43fc49c4f9787ea3b8476584171dad1c2639f874d0e921d1439487110a6a28345088a0923b6273c507862b22da240447d88d70e11107e7cb87490e7e107a7cbc329254e5614584844b07ee0fd4806944f0f6e12dc5028f972182476c7658ee1093e3bba7cbc329254e0fe41fb944f1f0a2784ac28b09201a1e7c50884970892151c3e887cf13de39f41ca8f96a89f4a9cac28b09201a513c793861529e619042a354f386524a9c3cf8a110ef6561429a841f1412476c327873313061e6c487888529e61722a27d2a71426112c2218a0b0d8e283435183292b0a2c24806879f1422112cab3869b1ded151eac28329161240341fb84970a8e513aac2ca0d0896110c3ad8759245a282c50995058d46327aa27ca0f141a14d43bd879f14221cac3cd890f11fa44f44c1861f289e1d8c8b68369139e541449452a787ea4a9a2a3c74906522c24ac2879f0a8e553c8068a072a5a4a646425585941a559c508544f88920fe41fb8a110fda39f41cfcf85073d107e19483f5083e513c7bc8265192a476aa27c41f06520fd4332875b254e476e5048a0d0d0e28443a2879f2a05107e194844b21820fdc1fa8ecb19d23b8420f8a0f141228343158ef325123f0c25b93b11ddd0ca622583f5289e476caa186970652535c7658ce91dc2107c9e1ca111487273c1d7899e86530fdc249873f0896513c8ed86972a86008400a801b07ea0ca40368219180219bc5758e491dbe3bcca9d8a43144e1344504432987ee124c39f944f092a005400f806521ea0ca43fb87ed06120dcc0e883d307e50ca68ed849507ee124c39f8015003e019487a81d30b624f0c33283292b073b54ac0c4511dcd4f0e24a83f70926005400f806521ea074c39f944f07f20fd47da8c1104e609c43dd87ef27860fca9f1c30127c510f60348663087953163db84bb06964032a07c1d30b6118bea62940f148e18bc4c641af835e06cc4a352f18a6e27fa491c92312750e3e3c7838ea4db00fc936491186ca1d8c48892f0aaff07d44ea557d88961a6c4d1557b807e2c12abcca1f0a6e2952797c72b1e5d53de3a4844b07f2008400a869b15a62a6c32d8212a85b0fdc1fa8577096d0ce619c8104a7f71edc7d853c58d2e1ed47d851e9935e53dc4c950ff926a1a1c4984957a60a04b4a16453d8a7a28844ab8539147514f629e93fb12952dfe1fa90fe94a7112c186869a938f0fd49cf44e18c2a535c8ec864309c2271c4e1868b132d271e529868b13622684490877d138e0942529ca53143a24d4523877d23d2271e488848089c3264c5108939138e26bc9e2872f09c22dfa9e1c34f07a24f0a819c343206553a632b8696a7af1f9c00a801f16a603440e893d6a98b53144c553d786ee008400a801f27ae03543a092e72496552c56d94e89ef30fe41fa93771f6a2d6226dc3f707ea13647bc84db1472130c5758a2c9ea30fe47a855778cc62a52aa3d547146926d682889b5131e0bcc4c0555980d20c2413d554b87f2195c2ee4c6b86361e244a2461daa9618cc30e8a4898d31d0caac49d78cc22c2401080150f4e2f7c34a8345042e4a740fd8c6b08a231a24e9c9d713a62662abac1f312864a7c0fd555d869612fa330c66127cd55661fc955caa031404aac49b585de0b8c4da54fd93fa0bbc4c853d1861e46b41ea8f35058223524e5c3f5086e10e40348666928b1d5c39d900c92870fe49e843a5874a250c1cc89ca874b0e944a25015aa0227f24a7d015129e157c4ac4ebd8892110c3db8578937f25eca7e83ab2a6118b64e189bf0c5a3af2ab9c6fb0d3555c64ff89cd0762251aab7c30b0e021bfc4d1c12d25b64c124bdc97b13fd09a61fc83f70e92126457293290b5209a43f881d115b60fca3d9c9b1135e268c490895d0f66268283ac2f520e9557e1c2899a9f4f07447d3555b8fde1fb41b98ae6a78711241fb844307ea168c9e155538b5e026aaa6c0811855315622583f908860fd465090090d9a31528ecd1d914a954661758996a85b07ec724492392461aa44994b3f93fa27cc49380df06d23e6c59f49edaa9a47bc47c89130f6227b2574ca4313ee0d9402886310cde1fd403285471262513c27484ed0ed2289c31ac90301be2004082463187f20fd430a863515d25474a168fb50c6226424bbcf3b147a54644bb4f3b9e7625b42ad896a9e77157c2b08a2483830dd463980c7069e0f3456d8f3b0382122c0bb53b78892110c2bc857f2a5a070c28f52898cde304433251fda0d619ba88bc3f907ee556a31bc3f907ea185431e86250c6e445c4c751db87ee4eda8ecca4f0d1626b288bcfb5148d3f1e2248fc6a07b1d2c22583f90d362b4c2ee820d0cd93f1e3a48ae091134bf437d85bc894b08ec8a1439387ea4d747b2891c85031d0c9bc41b1942227bc2258021002a)) (q (ReplayFast.packedGroup 6 0x3af47658ec70dc2164451b41c1949e119451c40dd84aa033c22483f9003e0fd406e850b0a0a3d944168265023a04640328c63083e1fdc3f687ad11361c4c75e86350f1e2b8430581c1076210fc0a58ed51c2636447768dd708ca508a44dc255019e03741fa882d04ca04746318119083e142c225900d0e921a5c318889a905b033c06e882d018e318c7c38372818f033c285866f0e9214141fa8f6504aa112c1fc8021002a403475e810b20c60d4c1a0834d2172011c0638119083e084c56941c183aa2ee404881c0818f075409180c7217d20b606e825507ee01941b98cfd019e0374282806506e60fd47b2850b04aa22744169289021640343a294d68217110c3da810a905b0fe43a485e30c8a403413383b10dd65392085c90919421fd206ec0cf004200541fa80dd021609943b8851d105a1d143a4874d0fee1fb494486650cde17fc63b83091283086c13a489d99d2106c76b482d81ba042c1b980cf07ea09943b8851d04aa403408b8bdf0f3e4b24a1980dd021609541b9900d019e0fd413287710a3a045c3cf84512591045e12a8373201a033c1fa82650ee20fe41fb87f70fda22747c287b7251252a408b866c86e70fd4a3f8c7e822f0c241b983f707ea12fc1a98275041a44aa085c0dd04aa033c1fc801507ee006c036810b105a48c46f3827304e2045c48385e30d0a2c9467e4907819e1dc4221825508920fdc1fa92890cca227448384bf26de1eec75d83d10392318c79f4907802a007c1a5834f2a9e107c8758b190fe922761fb83f50c6a40fcaae900c822f033c085848b091e045a416c419089620b43a287490d2e226ea6b8ef2905b106464983f9201a0ce454d8ef329ae553c3cf95371dce3bd436b8a370b2e024c70947879c261dce2c88eec8673112c3b9410b84aa033c22583f918fe042c247900d06721c2454d87738f3a1a6a384c255019e123c00d83f907ee4f8467e85e28dd7112c22187b50d8e1914a9b43398886037463f8255019e042c247900d091a005400d806d08961124010801f0672553c5ef87891dae1bac36395370d9a193c91893e1120e2ec43fa902702963e9c8e689628dd708f40678ed918221bac3b892888dd73b54a8e86d525460ec231ac7b5205654da085c0dd002a006c03682550126042a2a3cfc70cb24842085cc7f083e151c32c87490215151e63f841f0673112c34b8338883f0fdc3a28499077b1e7c80640dd819e112c1fb85a901ba12643a287490d2e045c19cd4d71dad045e1fb84990e8a1d24225869724a503fe2298ce881bb033c2d78c630b52168c276850304aa13042258443091e403406e8ed11da60ef435087b50d9a54dc30a8117067203fc49b8935123e24b449d83670ed21584480841f123903fe66f8e0b00a603fc4c78991130e26543b485611202256c20fc8ef01021bac170809a8673112c22187b52a6e1b1c3228b4f2865045e06785af18c60954247900d0f6a54dc30a844b08861b1c61486cd0d421dec05785a309da140c260801b00a23e04483842d06720c04322841f113a18d42a3882d23fa501408b43bd819e168c06e8ed3015e13b428184c100361c240288f8118220ef4516892d0c6e0da43b4889b08590ef61fe84a3149224cc31b83bc8e13033c06e85a91da216bc631825507ee0fd4132845519fa3b5a06ec0cf0b52106c06e9456877b0da47cd876881bb106420d80cf0b5e318c12a848f201a1dec05785a309da140c26083f90036110c1fa8f8101ba3ed41178c1127c2241c322827112121a843da863515560ef4a0283d50fde2ba494e89ed167d18d600d801f069e03cc04082d5033205a486845478036033c7c082710b5e318c12a848f201a1dec05784ed0a06130449b8935126224ec5d588f912261ec41de83c320d640cc59f441f81b6037c070878712390ce6516892d14620da43b488f91206244c40083390f61037620c841b0896110c1d8841f145a24b451483690ed223e448189131002041406d80dd12d652ac3bd92fb137609443528a311dea1ee4835441f8832106c1fe8a4912660da431a876884ab033c22583f70036110c1fa875d0eb61c4463e922d2b0a327c12a84991902106c20c8c39192a3e041388c710dbe0ec6a7d8a2a865330e420d8c8084ab56141fa8c7d0eb21d5c3ad875d019e16a4246921f0fda301caa88c4703aa48e40ad8c58819f0fd42a38171019e31f46408417190905c61fa921718fd033e8ed83f70e12125c057841f0652005400d900d0f3e3ff40b88b1f019e254c5288a2b04aa01b447f94f084ab2944028865900ca293c797893482e30ca4384900d0f3e476c1fb8497083e112400a801b0aa6031c0b8806d0cb2042e3fb8adb0612419a067c3290e1240343cf91db07ee125c20f844b07f2005400f8b1f02160194067820d15a5045e26995250209042e8ed8b1f06521c248068ffd0f3e151c1fb8497083e014422580150036110c036811711fe042c3b989eb15b61f5c1ac821f1852095452a89db145e264c31b873109a23b3c77186df1f31095612a8941076225524a0c63722da23e41d88913194225047eb895884ab0fe41fa89d912fa55c431b82551e6a0bac4d949eb87f20fdc3f78f8523aa276c4f589fe8ee7112c22183f50fd21f3c3b986410d8e55c4a798a2f14b23ecc525557187ea27544e88fb313b953ce1d395708a8f) (q (ReplayFast.packedGroup 6 0x11c65083d107e60c2461193e912ad017e06383f707ea280c5069585019a033c50780dd0e5e073c50384d9161240340ec8515022e24349bc87890ab2284c02f89e083b3281c501844903b1073e0638a03019e283c3978a0d01ba0334ac2844b07f20fdc22183f5039e131c6418ec30ec2403447c877b12260d7c508839b13c23e145098251136e559477191df01b20f2c69e808112cd0e6e508844b08920e043ca87d7073627ba1afc0cd2b0a073c0678a0f018e280c2638c83201a1e243f189e12ad627ba0e7c0c71406033c507872f141a0374066958509821d8458488f9201a244c3bd81cf26f21e2450989e104a20f1c4db95650f61073e5088a0d019e03742d49583039e53bc4cf41cfab0a2c240d6c3f719f9033e0e78771019e045ca8d81ac819f28340e78b090ee20334ac28bdf26f23d4450995371e4e282450580cf0d463bd208bca07019a56145068b09201a031c5018449142244d429b81171da1073e0669585018e280c22481cf140e3dfc584900d03b307643c18a110a9e095629b8eda83b3281c509952d140a3af42ad8edc839f28343f487cf0fb627bc5098a11078606b4473898305ea073c50586a30c46477c48c95672549073e3208f26835b1f6c50887cf14261df43f489ef0786283422584430d2e282434380cf1de606b4327898305ea073c4db86cd0d4e3bda0d6ca13141a112c2218a0b0d8e058e3518ef6819f283430a80ce819b28340638a0308961c6438980cd0ed61db44a2873d14221a5c50481ad0d0e3dfc77987cf019f185c7938a0a819b031c5018a0f019a130426340cd941a03745078729019e1d841af80cd139e1d1c3a581ac819f283406e8a0f0e261ca4ac28765019a3b7c0b18d8b019e06b4a3185d9139e0c9c72141ad94222834225869714121a1c7704163941e1ca43b280cd141a037476f88fb1f42240446b80c7140600541fb801f07ea02bc241870d08d2058c5028a11096e2bac24280d5140e1d2c2b581d90cdd033647d8fa11202235c50680dd0e52031c5018015003e033405784830e1a11a450281631422121450384f901aa1d2c50486870b8d058e06e87290e8628240b185c6819b2834ac280cf0199058e344899e819b283406680dd941e187c9a340cf8e261c6401080150e862f7c88b8a09139e267c10d94de819b240446b8a11148628443948a0d08961d2c34b8a090d0e173477981f3248e19ba063c44b019e13040638a0d019a1ca43a2876d0e921d342478a11141e1a5c50489cf06be1d94343862b1202364c46b83270b99033606380cf1612095480680dd019a168c0d6816308a23b4a0d6c3f907ee1e0c3eb8f850e1228420b1c0c7019e033428289290a06283c1b484ed140a16bc12a8a0d161240343bd84c1002a006c50981d90ac201b44c18967255623e44898251136e559404087b101360f0c18289ee819b09540638a0d019e2c248068a07019a553c3c48a1313c2058c0d68ed30ab6157cab641ad8982156475e878109e213cc48b8a0f125223f40d64163818e095450680cf16124034066878913c2553c5098bdf140e037426085970b121e0448b88fd02c63af427884f3141e24a40d6c36925561da430f898282c7384477786e10dca3bb474a877107e21fd2066c0c7140e095450680cf1612403406e8a110c6a14ec4a481ad019a165c2c48e111de2074436d90bb1dd903360678255018e2c2480681ad07ee037429a8499140e284429d8949019a3b4c2c58e0b03a2058c4f787f31e7a54520d6cebd0f6e4e8206ec0c7019e13043bd80dd0a0616bc2d48505141e383c7688929035a2844395952711f6234c229879a835b1f8c0d689ee81bb1c8c06e80c7141a0954067844b08860e7c768811717be553c77486e10dae1b947738eeb1d26036448482c51a7d045e31a8eeb0db61b7c36b8ee71d26045c774439f818e281c50680cf07f20fdc1fa848d0f3e284431a839f0ee213c43058a051d7a282c2a38a130fa23e14384c9ef073627822a3c55b0d463bc21cfc0c714220fe41fb87f70fda3e541cf40dd818e283412a80cf07ea31ec80680dd1d8a16a43cf8ec10c6a3b3436d86df0dae3b247468ecb022f1dc452987f681bb0fd4a1a40c7819e0fd406e8ec1018e16a4085c4511d89031e1fa80dd019e1cfc76087710896031c3a2874909161fdc34b92890cde3b14765903f06123b1c74685890dca28da063c3f501ba033c39f8ec10ee231ec12a900d022e031c28e810b0f6e1fb45ef879f1e09042e1fa8e0907ee006c2219529097e3b1c1a1834f0b2224bc4b6927d030634e4a758086818f03741fa81171c1231ec12a900d019e1cfc76087711eca031c0858ebd18223b347638591146e28d436f86a51d1a0c044de4117819e1cfc3b883f501ba31ec12a811703aa045420f87f6822f0fd406e8c7b04aa403406784430e7e1dc4224801f0a3a151c08b954f0f121e7c3fa8ec507c207440e481490afe37347638159129d151e067873f0ee214741fa80dd18f6095400d8f870132379c13989070e12107c2a3473f87ea037463d8255019e0fe400a801b1d9218dc416878f1d82099470481c1023a026439f806d1d1a40347da86e70672291c54d861b148120b61fa80dd1d9231ec12a80cf07f2140c318874915360ce4806478f87ea0374764863718f609540678ec103821cfc278900d0672) (ReplayFast.packedGroup 6 0xd3402390092256294c98282910b7a0e3212ac44b088632843664171819a1fbc04880c70a36017c03281710cda024406687ef013216bc04a8c54839f3a3c0e0c4511d2505c61fa8f272a6e54fc0e78ed51d92045c1d883050dbe3a5a066c09103b2026402f844b0892005400d801f07ea1d5c3b687710eea144427b87cf0fb640341328f272a6e1e5403681cf022e08ac97d83d5105502460b8809901221f6c3e781c107ea0334761805f0896005400d8443254e033c466806d0c9e197c13886c7076253947704171813202443ed80cd00be031c95380891d9e34f412a859f0167114476d4091819a3b3c0668099016607041fa8ec300be031c20c92a7119a0194336866f012228745278a2b0e5e3e3423488fb1f42114423f409187ea3b0c20c88cd254e320c64283f702e23a440488d3d04ae037436b8f9717be294c7d882550f6e1fba12bcc83190a17fc0d68ee104ae1d0c80682db8f3e50fa12bcc83190a112c224844304aa1eec7f3891b0fdd09561fa8ec3007e075c70680f50b0a112476e85b11ee21b3a0d6c3f717be294c7d887b50fdd05c637281ad1f2d02ce0e080cd1906321404c805f018e112c00a83f7003602cc1288edf04aa4a9c03682711d2205c436f86e50f9203749e28f9684ab0334767425187f20fd430a86370c4218ec5248fb5132102ce50e8a4f145624d431b872f1f1a11a41b480df11f6242c7d0855908fe120c29a80b3281e254a0e0c3f5019a02641fb84b70b3e3b6c2288ece82e3033c466844b08861b7c37280dd1f2e1b1c5ef8d4e819b017c06383f707ea03340b88aeb0382287c274892a8383137426f893682e305c426e84c5145905c650f84d11429033604c805f018e112c1fa87e90f9e1f6c0668171038228844f88a23142a0f0c3be82510c9e3c9c32089850c2a1a5c50c82f52a823b2c20b83f907ea4faca6184bd13710946511844b08860fd43638fb3143507062628a2f0896033c46681c10c821a5c51386871f2d0706518844b08861b1c51486a301b905c650e84c51455033604c87db0f9e017c063844b002a0fdc00d844307ea2bac95380cf00da233432786590cbe09c43638f9729ca43fc26f8a1c8133017c06380cd013205c426d83390f8a54b20b8c0990886033402f817108923b3c0e089450f8a31ac3ee879f2a5a15e476d8edd0b12278c4fa8397134907060668ecf0132017c06783f50226031c1fb81c104a2287451b872f1f1a23e447d82db1f42095451584bb15d654b4a1680db126a1f2c1b4927d0ecd095623488f108fe25cc2cb85391c1a06fc4a9425180be033476781c1013205c46428bdf1f2e033c46692a707ea044c06384650dca285c748872f04e24fb44c481f304ad0266066805f019e23340b880c707ee094404c87ed09b61d64767846514764fdc4d2868b1f2d0266066805f019e23343b58098819f0fd490594cc81331d5c063805f019a0944224854f02e24a9c225801507ee006c1fa900d019e1edc3da84b701ba02647cb869711ce01b42f2864104aa0ce619c84d70996285219cca25098a285a12ac3f51d9e3b0c232950714490946224854f143a28dc52884d704a902661fa94e50dae02640488ecf1d823b447698e0b1a76127cabd40cf8886017c06681710eae112c3f983770ef206b47cb80cf01ba0ce436340cf8fe603341bb8779019e017c7cb825106731904a6b42519942045a06ec3f51d9a3b8c20b8ed8819f0334a96844300be4a9c063844b002a006c1fa806d0992193c32f8ecf1d861b1c7cb83b10dae3b8a066c0c7019e0764066835f0eda403406e87b915b61fca06ec25107f20fd406380cf08860764066835f0eda403431a860b00be073c132844b004200541fb801b01ba045c7c287b7052e0dcc28b806d2a52196419c8087012a302431643738042006c03284a481bb09441fa80c7019e0764066835f0eea017c13280dd0fe60c1404983f281bb031c06781d9019a0d7c3b6900d0c6a0fd402f825104ca112c1fc8021002a0fdc00d8f8501ba450c0368301221103760ec80c7019e0d7c3b6900d07f209441fa80cd0c6a182c02f8265002a006c115806d25ce177406e435f87ea017c1288265018e033c0ec80cd07f200841fb801b0a2a147c3fb87ed121a039c09080650f7e1eec1ac860b194208ea128c0c70892033c0ec80cd226a017c1fb83f50ee2145428f87f70fda2434073837503aa011c3db82512592048c29e816923c244aa128c0c7019e076406687710fda0fdc1fa8515121a1efc28f87f703aa0dd404a83f283b3017c06383f518f60dcc63f8c630832047481b8c92819f1d7469b40cd80be031c1fb83f517be03348068945222e1e943a185150a3e18c448680e7019e1efc3dd8f77039e099476a8ee71de6047436b8e130b2e28da067c05f0c62031c22484430fea4edc2bf837507a20fcc555830912ad03361fb83f917be110c02f80c70896112401080150036007c1fa87130f121e0c06680cf0ee209942ee95371e4e037428b806d039e045c97d83010afe052c25f91cd26f5045e78d81171385073e1fa951e822f3c6c4e089c881bb0fd43b8826509fe01943178ed51d923bcc77a86d70761033e221805f018e112c28f87f5149e070452b8ca10d9a27143538ed8819b017c063801507ee006c1fa875f0c6e145428f87f5121a039c2c1837503aa)))) (q (q (ReplayFast.packedGroup 6 0xeb44f94107819a014c1fb83f5020e281c51284bf069e0d4c0b8943107f20fd43508613146a1bec37f954504ca023c6a182dd056e26f20b8c05308a60ffc37d86f11de9041e02981072861048677386f51dd504362248553083e2382083c58908921bec773810582e643c2072c05316120fe44bb87590f9a1f1c28e81cd265103360298e130df60ffc2298e0a818f105c9d840918ee22c24224805f0aee02442a780998f3e1e94806409181de1dc49e68b09089611241fc801500363eac279841f0f2a01b49ae83cd1095017e58483f90a2a3af47d54053802a0fdc00d844307ea031c02f8099012213042d185af0b520764066810d01ca12743ae84f9097e54a406d812102e2240444c8053010e04140d381ad197601b404a8106835b017c04884c10132168c2d785a9019a0434072849d018e13e409081711202226422195290036014c0438105035a071e2288ee4835b017c04880990b4616bc2d480cd021a039424e84432a52006c02980870982031c27c812102e2240444c8105034e23e43a783f707ea12fc06d81ad190e338c69f8183012a24744af8e9306d20acc15a8874835b017c04884c10132168c2d785a9019a0434072849d018e13e409081711202226422195290036014c04384510209069e1fa92b508363b1c70494dd1a7104167688e0b1da610b4a6e8d3a80a7024402f80cd021a026407283f707ea168c25f8353068616a40298301020a014495a826504ea41cca1983f5083648f20b8cf8d0ed20da44954105818e017c04884c1013216bc0ec80cd021a03943ae84f907ee0fd42d184bf01b604840298301020e54a408289352066249c48e817105e624820b8c19b1d2a060c08dc0891a550416063805f0122130404c85af03b2033408680e50eba13e41fb83f50b4612fc06d812100a60c04083952906d21da44818801020a046c4b481a7206627c208dc0af00be033408681210122130406380990b5e0764072875d09f20fdc1fa85a3097e036c0298301020e54a422580b5023640cc0b8896512c20cd434c896f29ea25720b8c099012216bc1fb83f50b46017c066810d01ca12fc0298301024213041b487692a52031c0ec875d09f2036c083811b2066240446b844b034e273419a869913ee26743448e99054a172208dc973034e40cc4fd410787ea382470582510836287449a81070901014e09083f707ea026404885a300be033408680e5097e0d4ca9484f90eba07642d784c1018e0fe400a801b00da0994336866f20c63cdc0b883f504ca0d3c1a180db021a071c1608305035a1fbc46a811b015e095402991931249014e0d389f100a6260212ac91d12d2256c029c05318a5071e350819b038e25cc4ad82f112b9071e0cd810d038e24d4495893b123e3e341e582f511f2249c48987e323be24e20e3c19b034e40cc85289fa82430fdc1fa80990122168c02f80cd021a039425f83532a5213e43ae81d90b5e005400d8975126e071c12b806d13220484132805320c632ec162825484af24dc527830104a209560d3903313f9094622583f71c16384c70186e50dbe385470b8bdf0d2e1bac7d841c78122026402f80cd021a039427c89370b4654a44ba83f707ea12fc1a7801b0886021c09081c7034e27f43f187d70612556a0e3c05f012202642d780cd0b460434072952912ea13e449b84430036021c09081c7138a293c70982711c060b9c4d641c787ea026c18489fd034e05c670494531c150486048809900be033408680e509f224dc2d1952912ea16bc00a801b00da26440298cbb19ca060c655410d8c6e094452740e580be024404c85a902e24b24090810d0fae1f2406680c70a3616bc1fc83f501ca3cdc332903d137d03963eb87c9002a006c221825505c226d404d837900e2021c07281c702d2048a12ac44b0d36066c187825508aa227212ac44b0d360fd47659533137d066e1fa8cd11d1e106c7464171821a03340908091018e146c0328a91023202643eb87c9228226fa090c099021a1d643d68091019a031c28d81d90b5e168c2c2805f08961124010801f07ea09947098eed0222048408c8d912846375c0b8814b216e48041ec417181220334063851b07ea017c1328111013216bc08685a307be02240cf410d81220334063851b021a01940b893ff1c0e32520b8c091019a031c28d810d02320484032817103b2017c010801507ea2f7c7c8811b0c6219bc10c8ec91b223c9ca9b8e4907620c9cab8411b9f224c144a1410d82e2024406680c70a36076404c805f0336046c08682550e86095c5ef87e30b5200543d58071018a46b212bc3f5065231f212ac3f500be0994066844b08864a2491683f50122017c13280cd03b202642d7844b08864a2455586cd227e0b0c04d419b87ea024402f8265013205c43f180cd018e146c0ec85a90b5e1124010801503360d0c1a7835701ca3e445ef8255268623543d58743251219bc10d905d25010956224801f202a051460a8947127a25344a588af12b1066e02f83f5012202642d781d9019a031c28d817104ca008400a81231f5a0d141b7866f17be084c4a1417181220334063851b013216bc2d187ef02e20954184809b033640cc7d6419b8036110c08680472076066c650808684ab0fd4048805f02e2099406680c70a361fbc04c85af08960fe4010866d0cde09548318f3506a6) (ReplayFast.packedGroup 6 0x31e06680530132281c2cc80dd07ce1f1c06340dd80a60c343f38e9518e2073c02f8e90818f026450380cd00a638940d781b10b350266090805280bf068c584844b08920fe40108443265616a4821805f01320434279841f1f56070c3f887950afe5534148838a812303340298091018e03740d681d91da506b602980cd0122031c06e86f50df60ffc38086d303b23a3c76c80891a7606a6a6c80e5856e51f206ec3f907ea3bb476a88cd0b22114c1ff86f10dfe182c06e85a92b0103761fa8ec903460fdc00d8443146a0ff451284bf2a522ef44b6892f206645a2063c09100a6037407280c7034e03347768ee70b2216a450340c787ee0fd425b81a903b23b240638ede835303340298edd0b32281c090c7df0fca1f4c3f581ae81cb0374048805307ee0fd47698ed51d823b443808e8f01ca12dc9d88ece81cb024406685a90ee2281c0728065246224a4a9481a912cd03965038091019a014c00a83f700360fd40368111097e1454502855b14261f5446789ee81bb014c2288ed50df62df2048c0cd00a6039437a80dd0b4602440d68a0703ae3b642cb812083af014c04886fb07fe2d7402986fb07fe1c0404885a3140e073c22484430da60fd42cb8ec1011234ec84b82b710ce41220e7ce8f0b2e3a4a0d6c0cd01ca037404880530e02075c0d681ce83af039402986fb07fe075637a94368123112422185a31fd21dc4584809100be02642bf84f3038506b602980e50df60ffc15481ac8367114473441ad81ba13040728051035a240444c81d9085906b606e80cd01ca06b422484430b4606cc0ea87bf1d6615fc1e8905083ab037400a801b00da044422484430b463fa402980e50dea1c0406681a31612112c0ea94a716d2176480687b70afe02040cb838905b106ce06e80cd01ca06b422484430b463fa43b884c100a61bec1ff86f516120fe40d981d5294e2da42f189430e521d243b08099147255e45ae41d58036037400a806d0892110c2d18fe901ca1dc4260805303ae07543f0905083af2c243ea87b7201a1ca43b08991138a0ba44fe41d58b461dc4029870118e61fc20d9c7710b4611241fc844307ea0d343df86130afe2da41e889430fe106b622484430b463fa40298b0907f200541fb83f51f7201941399231095e070c616857f07a20f6c0ea89230366267206ec05301ca1bec1ff8559019a0fd406e81070fbe1f943f5859f035e513c0d68f051d8106b620b944281bb014c0d18b090892110c3ac87d50f9a1f4c3db87c7201a05c42bd80dd140e166c12a8065035a3b3c2cb8eda81bb110c22480530fa61f540b8857b16121d643db900d0f8e1f340d180150036075c76780dd00da02cc0d6c0530dea11241fc83f50a9e1d24248866b0ffa495a06ec3f51d861f4c3ac86f50e022c24369827304c2064c0d680dc82e30fdc1fa942d15d649f40b8891c83af014c3e987cd07ee0fd412b8a3909ca4a64575893681cb014c0728edf03ae1f343e988cd04a9095e1fb83f509c613442748a2515d624ba12ac3f707ea4a2c50341d78ab2014c08387df0fca1fac46681af9426284450789ef0e562442072c0cd0346014c22480150036110c2d180e500da0c2c7e581c30afe06bc1e8906683ab28f451a86a9137906be2d180cd01ca014c00a801b00da0c2c74b81af07ca27d20d7c4490886168c06680e500a6005400d806d1f96070c2bf830b1d2e0f9449381af03aa13c49ae854d2b0507562d18c9500a62c2428f809913e21f649788ee68387168c02987d50f9a1f1c2bb851f24fa0e4c0b8c92f0356249a072cc9500a62c240b887bf0d6a0dcc15680e482e3168c1fa8c951612112422185791eca560c04cc099228903962d1805308921f1c072854f2b05039664a805316121efc35a83730f763bd43d685a307ea3b243698449088613cc2bd808124da350a066c0cd0126039206ec1071a7a03743d6926c81cb033407281c302e2112422185a71fd2014c58481d503ae0ffc37d958083af114c0b841c38b4e014c22483f708860fd408392a70faa1f342cd8aeb180506b62258021055a0a4460441718892039422180cd0b4e3fa40298b091daa1bec1ff81d70892110c2d380531d9e041c3e681710af6070c266417180a61f343ea83f707ea2bac0d6859a820f1124221952d0af1039606680e5020e3b4c0298b0902e23b5437d83ff1902075ea2181d5802a007c3b78173021905c61fb83f5096e014c22483f51d823b3c24f8a25140a161c94c84e51da21f644968115839a154a083c3f50b5e05c47608ed3093e3b3a072c0cd00a6041c24e80e50fca1f4c2d781cb03ae06b4494811509a63b720d6c093254d04564b3856114250396083849d019a014c225802107ee06b412a82570e021bd43b88dcb0a2a07540e681c3022a03944bb9509093242dc38987c307ba0a5c1d28d5684af095424e805307f2005400d83f51d92095c13283fd023a147403687cd1f7225dcaa38a4c84af325412a8b09002a007c50385890aba3b9c4b3876f037e043212ac3f503b23b7c24f8ec883b3069c02941ad893a014c1fa8ec71dda1c0474a81ad1dba105c50392990fce1f3406441ad87ea3b1c24e8449003e024c6e58ce5039a070c08a841b028a25246c781551ba9041e066805302e2041c77681a78df650c20b8c05307ee0fd43ef87eb03a616bc25b8a2f129a)) (q (ReplayFast.packedGroup 6 0xa5472c40cd80a6024406580c9008e008400a866107fe1f843808217019a0374a7e82ef019e27da06ec2ab1c61033e39681f7255e16cc30885ca819b014c065898b1322260439685b306ca1d8c48088d70556172a065c5e7008e4ddc30e86610c310326023802107ea3bcc15482ab1d2e392494d843a8123112c342869d0d322c9437886fb17be4f7c64a4053808e112c22483f9012208f402980cb01921a6c91b956f0caa5524aa294fd05c61fac4e28a3926aa03342f087490e96472cabc89d903ea3912066d30506d6112c34d80470caa55bc5bf83f28193014c048823d008e00541fb8c690f3a032491180cc8197014c0488223047a00541fb862701961e7406480cda7fa175c64a922e81931e740238c6908960fdc22192f901923ec41408345245a327c633929d03ea545c35189dc81970d9c023844b07f20fd434d8b092ade1954aa4843b1d2e3254260805105de1da4480885504a607cc14c85e11cda1d2c5bf808917ce25ea029c0cf012208f404c89a30222011c0298a4f05e2032c9e391d919323a645f083051dee1a944e240cb8222014c5278091047a033c98280990bce112c010844305021b1c52b86a3193e3bdc066946280a7024411e89a3019e176498281f301320444029822306ce0374429885711b224143b4876309821c14397872b0bee047414080cb143a1a8c51140cb8982011c065950109cd04761fb8a212a8645fc24b40dd847a268c0888047082a093c61882e123d60bc44e189fb29960f3c45640cf8222014c048822308960fe401089430b7a178c5678729019e4ab44808855137e44ac1e6838d05220c1406e82a50552392a06ed44105563a62067d1d91676276204cc3f9002a1c649fe85e28123011c22583f9002a026404880cf0222037438c8c9315a6196c9fe4111808e198432a89a281bb011c06e810d8cb64f9a06ec091131e033c4c9868b1932268c02383f907ee0ebc1d0897d12fe1d2c5678f8517c2058c4ca40cf8bce011c2258021002a110c6348f5112861d0c32d93fd131e0a0436389950d46327c77b900d019b1e2415182951ce1024604c85e7008e112c048869b019a196c6498c9517bd0336225869b002a03349fe80c8819b263c2f3844b08860a045ef86c72a0a2652064d1f518ca0a7c6364091808e1984634956f0caa264c74b8091054a392204cc5e7008e0fe430a805300be1984634956f0de2264c9e480910bc21d2c1d7897c81234c141d583b3130224fc12f836b1631017e30a844b07f20fdc911869b25f21d0c106805f2a6e1f2c7c291ac80bf3afc30a804727be2f7c18d833d2ab246b2029c615008e4f9c4d1404780a6017c06480470fce1f9404c404780a60fe41fa80911f7208f402386152a3a033434a8f50819b017c048823d008e185402983f907ea3ee4a8e95692785032602f80530faa1f1cab0405f80a60fe41fa80911f7208f4023861500be1f543e687c7019a547202fc05301220c2c1fa805f008e106430a83f91f72112c0108015088603243ec87e506f6033c06e83ff0e061b4413b821b08920fd45a981a11cfa26bc3cc8ec481bb033c02980c90fb210aa067c05301921f643f38091019b55a44df40c987ea017c023841918fa014c1fc80911f7208f430a8b092a3a03245ef8f5081930244029823d008e18541fc83f51f725474ab480c9008e0fd4048861500be10641328065019e005400f80d5091a042a064c09100a608f4023861507f20fd47dc951d00be106463e8265019e0c2c584844904d244d4085409181220334064804701ba18f43148a4881bb2644312898c819b0fd40298047019218c430a92630de2268a064c0470c2a014c1fa8983141e18a41b3863314162824a5386b524c626dc50986a10de20f247a892db1422273c3be91df122e245447e84c11cad024602987e70f9a1f94048809981920f9a048c0530fca1f343ec875700be011c30a8b090896112400a801b08860fd413280cf083201b43b6811d0222142c5d3900d226a15e43ca8ec51d8e14f44bb813b07ae30ca02fc05f1d1e0fd476080470c2a014c1fc809107fe1bc476c860b0bda282c4d48099131a18f41778a490fce27e204cc3f51d82011c029809107fe1bc476c85ed0c2a0fe43058c8116122f7c4d4844b0d3a017c7478099018f0a94720409997be292c10683af13a9024602f8e8f07ea011c30a805307f21a1404889a30ca63ee415493448123011c02f8e8f0122185402983f507f2008400a8217047a3ee4a8e87d90fce1f343f280c90132186c4d4868d1495026615489a681231a1430a812d1c82170c933405f87ea3b04023861500a60fe401080150df21bfcab7830b1db2182c1ff82170bda39042e18a3e808f014c02f80470e023b52023c0530132017c747809119be033437d83ff018e0904720823d034600541f282a900e226744cf93050fd61f9c8ca9033008e147c95340c7818e1f841f282a91339031e3698cdf08920f9415482ff10d6202422a8ed101ba040407c80c71d9d03761fa8ec119be00f4224805500b6009c95380c7a552362204cced500bf024402983f500be069c132405f819a017c2c880532ac6281a02fc091019a014c58483f907ea031c170845307fe1bec64a8eed04ca2f7c04c8a070b32165c76f8ee7228a3eac02f84f11d79031e048805307ea031c13287010335) (q (ReplayFast.packedGroup 6 0x1f2c79b9117136a0c3c0fd8e3080bf0fe41fa809113462d6402f8087192a255ca6b860b1e4e1ed488b4091a7ce011a047c5371dd1021e02989a91ef20322040c31903621fda02fcf791de5014e02980cb135e26b4395805f011e02041ff80870bce011c76b8091134e272c2d985c7098222fca2a409187fe26ac7798c990632011c567865b03e62f844bc8ef70446192c36f88f280bf032c0438053008e112c1fc83f500be26b44d780910d3655a439586550e9625e421d85e104460d9c956805103e64dd2065c0870632032c02f8bdf068a325494e85d70121032e04383190e8e4de404080530bce112c22183ff0d8e3bdc4d586a31361021e04080530896008485f80870196036c0b48dd9239a39bc5a3955e81b7021c065811f217e02042f3844b08861e8c06d8b2517be4de49168c9f243e043408b411f808e005400f95012a220352086c1d1060a555206dc9d7008d032e04380af0102014c4d68999135e1cc406583ff011e45b448088fb2a62449c46b8873244e07cc06d8fb7134d036e023844b0042005400f94f70b7a0354a9e8ca10521032e023844b002a007c1fa80910d361954330843b260a019c572874901a9021e029804707ea032c02f80871612198437d843b192a36440338bdf13320244982892115ca02d475440878196017c1fb8087188a36446238cfc810f032c225869b217e554406587a30f3a02040298999134202d40438920819702046c980810196014c9828bfb1331032e040808f1de60ffc02980470cb626ac4d689a7133216cc39692851a61023e04083ff00a654d44d5405f80a6179c023805f0cc24c9202fc05f0195021e02380672a220fd4592843926f2403427e87f506ae0d1472f812281031a14043811100a626ac0438047021a021c2f3844b0886020404780db16120a02079c98705ea27ca06dc6c729c9023e04386850102250c0f9922300a6011c170808f060a26b44bc809904460a04a2087f510ae5404a88890513422cac490408f8042006c2f3823b010e1a14040894303e6014c4d689790132265c187836704460a04352822107d20fb44d881ad10a60d6406d870a8103020402987530bce112c010801b08862c2404787ed0fee1d6418286cb047626b44d78979132e0a44432913d06ce088c35283d901b623e464d899b078a21d2047c08105c2488c043868500a6011c1fa89c7011e014421c84c101e60c144ce89ad135e25e411194ed03e60e9c567899881e7011c1fa84390a02544434284e10fae0c3a047c08105c2488c02989ad135e3e744bc4081810e1a1402985e7008e112c22483f9002a110c00f808f025a178c56787110e321d24a7286c70d961eec156811f2a221f5c2b880d506fe02040798435012616c42aa816d029a3be483a897881e7011c1fa95530871020600d801f227e0204079411f808e11242a78171086a047c7498e8f1d2a16244d2411f8892153c3728cdf1c82047c768417189b63b3c3728e90823f09044c989890a6e2612047d223010e1a14029804703e626b44d7957d12f2026489e822306ce240442a824f0db206b45f094e4810f047c04386d329ad021e043811f29ad021e02383f5010e10e4330811f011e033622a8b5c811f032c02984490042005489a848d091626b44d38979042e1cb495685b3066e2404a15945a810f032c0d0804700ce069c21a86f50336047c02981cf03aa021c04786af0f5a1fc406689ff08a60f940e1408f87ea23ac438881b2092114c7608e0b1ebe023c69d40cda89e1e640238067011203341f284531da216b470540cd808e10541fa89fd124e114c17d84d51d8234eca4d8866810f011c330811f0d520ac415b80cd0fa6021c3cc899305d227fa043c2ad089600841fb801b0886007c1fa87f103ae1334a168171096e021c6048d171a7e0a5c9d18f3c83af112c22480210036110c7338d3d1db60a5c043838f0aa507563f59523289d073e0ea81a781964cda0cdc04707ea4e7c02987011355047e0658053008e047c33087e108a6066c0d38e4112f2267412083e519be070e0498e0a834f011c64086611612480c806879f2885047e08f81a683631d1c9bc87f4823f1a14369811f0d421a8c35294e50196014c2f389b1132e1d643c18301222e199c4ab411f81964cdc2f380cb0da6014c02386671396130408f94e5060226b44d3899723de236c113411f808e1b4c2f380cb1612199c4e58069035a112c010801507ee110c1fa86c70f6a1b2c7d287bb0f92553c3e5911704560c040d88251023e146425f8343128106c60d1809b059e0f648d641af87ee1d141de8492835b112c221922d193d069e02989aa8343114c0cdced50e023a3a0b1c4531d1d03364ca82e91401014e2f380470896008400a80530122032c06680cf2366198409dc217023a0a4418380dd85560aa471840cf87fe3bcc33380cf01ba392a067c04700d233a41ff844b07f2008400a83f70436099c1358e99019e0a4414a83d52ab63e1479e8071065a05946c983f31c2a1fdc1f280f92a22249a067cbf31d31033602980cb0122179c2258021002a03240668667019e3264090c0dd1c96086c13391171d321e2414d82951cdd03762258021054a0a7c74c8e6f06020a42067c2a9019e112c01080dd06020a4408ec2a3055638b2067c2a90896008400a821b04ce31c488b82a30f12) (ReplayFast.packedGroup 6 0x11c01080910cc622cc8d6409180a61f64225808f0d321f140238f272a6e02447798ef70c5e045c03493e28123014c3e287d92a6e3c9c047804700420054064821700d24f8c08b80911dea26ac4d48617134d03260298c6b249646b2047c0530e7631ac3ab80472a961e7488b91ac810f014c0238087011e1974a7f87cd01920ffc37f801f8892110c029804724c213ec2bc85070a9e144c22583190eae1d0480687950042005400f8b5301a2033c14886ab12ee071c76940cf8892110c2bc838b12ee1ecc735829b1d29032602980470cc21a143298053004222ca047c08700a6011c22580c90cae023a065ca3714761a1c51940c98632014c3ab8741201a1dec1f0804708920fe41fb83f524c2141c28684fb0a9e1fcc75e86351f0a182c05a875501923b246488ef51dce3bb425084a3019628d44f285f50be61c3a065c5891da9032602380530a0e143427d80b50eaa0fe41fa860b0892153c0648eeb1d9a326c77884a10946032c2c48ed8819728d44f285f10bd61c3a064c04700a6141c28684fb016a1d541fc83f50c1611242a78513019217b42f485ef18f23b1c76280cb13ca24bc50b83bf01be4e02065c3f50b123b02064c4490a9e292c5238a3514361b5429b92e71dd102d61fc83f50c1611242a78a2f142a289451485371d8a3b9c2f68eea8133195c32e808f8ee21a5ca6b8ee0810f0f844df40818036014c02380810e26552c0438edf152a18ba043c01b0102021c02380530e26552c00a801f07ea141c28980d506ba023c0348ce919ce33ac66e8caf21fe55042f680b513a9023e0108015043218bc779953b1c91021e2258443295502060298757008e017c3b6954b201a30dc64980690c5d017e0298757008e110476f8c8300d218bc39e900c8037014c3ab804707f2005400d801f07ea3c9c612860b06921ed4806876d086d014e023844b07ea017c0408087011e014c3ad80992a22032434b87ef189a190c2b887b5087610dc806946300a2130428087292a562a1406580cf126e27644148a1e819f014c3ad844b00be021c064869701021fbc1fa8047189a1ed4a3180992a22190c21b8501087601442b8808f201a1ca4a958a852a5e13043078765019e18e4a8940cf920223bc47c80cb0eaa014c3ad844b00be021c064869701021fbc1fa8047189a1ed4a3180992a22190c21b8501087601442b8808f201a1ca4a958a852a5e16bc3dd86a1241a087c3428eed1d92324470986e909460f8c43a40cb808e0264043808101921fbc2b883f500a6112c02f86970c8610dc280808f0eb631343da900d0e52544421d805128c654bc260920d043e183c4c38a2d01e61512064c05300be0fe41fa86f10df6182a04cc053010e020402f87f70fe21bec35a405380a602044fc808714960eac4d4408f964e017a043c05f0f4e1a145928bdf19021144645408180be1a1404080870eb6023a043c0810f96017c3f08685010e0c1408b8b25035a2f7a043c0810f96014c526805f0fc61a14043808f964a2f7a043c44908861d747f49555191e072479d408180be112c04087d50d35020602f804707ea0204a8880670fda1bec21d408180be112cab9805f07f20fd4040860b0de23c9a040c08100a6292c4ea83af1351020602383f5086e130402f8a5300a60fe41b592e70de21fac3058a49149629344998a350e56549c47c891307d625c41e881c907e5017e02f8081294e005400f801b008e19241fa8c2500a619841ff83f90c161be40b180870d421ad4088942f20a225e44cb89b1134e1f841e492af15a226ba043c3ff008e19842258021002a0a9c14e811105220794716408180be014c4d480470cc20ffc2258021002a044409d405f80a6011c2258021002a017c30a80810cb6183c52389a9147e1a2464c8121019d020602f8053008e112c22180870c860264523898d1352023c3458a4b05021b1c0488081060a5392040c0870132014c02f80470c8626a4523898d011e1a2c5258021002a250c109874313f202041d4839712a227a42a587aa8123112c22186c700420a4408b82a31ce1023e0238643148e26a41788415089600841fa8c991d963a640478be11dee02346a2803f23fe225c40d807722d60ab492f408f959e55fc725408780be008400a8667042e021ca6b8e4b03f602441b5808f0fda032c74c80c9079e2b9a064c44b00420a440648e6e8197112c0108443060a0a443668e6f1dee0a7c4d589b10d4e265a047c36b1c9647a4225844907f200841fa8f370fae0a4473790e9053e153c4d0808f1349032614c89ab2a3225e2048c08729ae017c33383f907ea1fbc79b89b5061e3a62043c0150042085c02f86672362011c20a844b07f2110c1fa808701223b2c725957503f64a7488b83410f12184c14a86cd01b239bc6a2829f058a26ac4bc90751d31024602f91b10cce021c00a8021042e1854023844b07f20fd404891170e8e4a7c3bd87891f06020414a834106de540408e8613124226844d689b1133a1a84595944b279d024602f91b1002a008410b81fb18ca0244806879f2879024600a8021042e07ec4e9805f0cce18541fc83f50e521d1404893d105c2017c30a844b00421f8c1828291023a26b44bc899709b208a2048ce3101ba26b44d58979134245b4175907511f6265c650887306222482043c0150042085c1fc83f50f06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48600a810d1c12106c028803928b245fc62c8dfb1ace00d4809808d22ae053468b8db3013e2e347088b0f1c2e048421d8e1304fa2c2c2f6889118262e6c4189011061a0e5c5fb41218dfa51c485382670bae43b421c86750ce643346ac411f806a1bf4853826722f6175c3398106823b14848df410d821a517a08bc02720223d24820410d9c06516408686df022348ec70b410d9c12516408680471012228c12081f3083601442338111087609e47098b39288e1bc470b4111808e201c42d88050222385c8ad8dff022b19dc5b24111802a316420d888f23e63d2c01c86ef161e384454b855d1c1a3e8c98b8c051a2d043670194591c1204346fd8035202645fc8ab814d1ace36cc91d8e1727b6384c30493f31bfe40448348b48821b009c8bf8d66820f079430986670cd21dc421c40f3842e279c06fc1c50ccd037634781ff074e0bfa06cc5290f7603642fc8c1881b70a9453b40d9a07e03463ce90c2819f147c05a851c8197109423340c98562090414c87f8817f08bc3228f4e817700545d640b58e92411204cc327269a4362048c5050249023e05f80030175021e00a816b0a4e02948e487391fea00cc89d8553231615bc0e58beb283e067a035c36d041a4bfa02fc015046608e4011405386122f72023c41b1ead008621391a4803f30047a7843e80370a447bd90e4802b0fd400a8021008e014c00d865d0cc253fc3ec87cd086e141c03593b92ade007c109401b80a6006c3ee80908037006c394804700a6017c342954b29ad01ae00d806b148a1cdc510406b80361cd4064405f80361ca40298757008e01ac02f80990f9e021c27d808f1d7a40349738c96811f01ac02f844b1dde023c34b408780a602643e7806b00be112c043801b0e52036a04cc06b00be006c39480530eae011c1fb83f5013202d45928437201a195c5a78ee11dde167c2498ee908f62884064c733143102d604c806b00be006c3948053008e112c3f9810706ee3bbca748778813301ac02f8053008e112c22484430a1a13ec2bc80878d363bba02fc0530eae011c22484430f8a1f6c02f84fb0af232345ef8eee80bf017c02987db0f8a041c76e406b80a6011c2258443010e01ac3e292932a6d01ae043801b0e52014c3ab80470896023c34b8c9700d640342868634810f014c3ab844b010e3bdc64e8bdf0d3501ae1fa8ecb0ab2006c1fb84b71dc2127c0358a2e811f014c047844b00361ca4023869b2a95023e02987dd011d021e00d872900a61d5c02383f5164a403404380991482195caa584370f3a141c52887351439026600d80530eae011c399873714a2287428381ae810f006c39480530eae2c948068559008e0fd404380990982127c21b8ecb0cae2d3a04cc44b01921a6c0298ee11dae1dc4065408780a6011c1fa8087019202d432b84370a0e143404c40c9964a014c3ab8bdf01923b5c065c6db1de502d6029804708961a5c77085070a1a1dc404cc4fb0169021e00d8053008e0fdc1fa84c100be12dc21b8a2f0cae01ae3998a268037014c023844b07ee110c1fa801b0982017c03587e50f9e10dc32b864d0d2e1b1c04c8559096e021c7658ef7093e28ac51486a314610266029806b0fca112c02383f50036130421b805f0cae1a5c0438eef1dae167c929408780a601ac3f2804707ea006c26084370cae017ca6b408188a23baa035c01b0982033c02f8053008e112c06886570cba1dac34b80d901ba020404380df1dde026402f80cb09820fdc26784c321fe23fcaa0806a81bf112c029804701a2197400d805f0cae1a5c22483f501be127c76580cb099e161c2c790ff1d8a045470440df80a603443b587570036011c32b84c101b20374040900d0ef6193432e861500be28ac5178a25144e28a42c386870b661e6c2e38885121d020626080cf002a0fd418c8c7b26e63234632849f0101037626080db81b2014c3ab8ebd2a050366029875707ee0fd425b94c52a59034600d84c12a1a011a067c053008e0fd421e408780be014c3ab80470896008400a83f50cae1dac34b8219201a3af40438e4b1c7e391c24f8099945628bc3438a26810f014c023865703f502064e88a2703f2261a035ca330986286202fc4c100a6011c00a87dd0e76023cabb805f06324dcc0fd8c6480bf014c02384c10fb61f14a96875707ea06bca8784c88037014c035801b0f8a1f743ec808f140227ec4fb80c91e4e54dc4fc86a30c2e3bd200dc053008e112c04c806b00a6011c2258021002a0fd404380cf00360ddc3e88f272a6e017c28384fb27ae1a6c7ea808129ae086c7658ef31dee511c725405f80a61de4389805e803701ac067804713f603442208edf003601a4a1389f881a301ac4ff80cf00a61d5c023844907f20fdc1fa85070a1a1db427d854f13e227d43f989f308d214dc7c2875508fe3b146448c871dce277c455900d0efe200c31a85eb0c1627e2067c053008e112422183f529fe1f9c3e6843713ea27fc28384fb0a9e27c4aab85790a6e3b92043c053008e144c033844080d7014c023844b07c2021c1b0836306b6024406880cf0cc2193c03586590d36535c49a89311266185c77940cf80a6033c02340d180a6011c22586570cc619743b88697131654e477040cf923e25f42899260810f021c1f080908193014c3ab877119062f7c4a282db1dc10246047805318d6) (ReplayFast.packedGroup 6 0x22467343a780720ea4086841b007a0eb41d38591073f3a541cf8e6a874f00e41d483af074e3a5a1d7c5a90f4e1dc437d87f70fda2d8c1e987c30e4233f21d6c02907523a6ca39880d1012228c1d685911de10eb62d487a708ce1b4c5b193170b824d4473843a98b521e9c37f931f0d362d8c8dd854e874f51cc36f8b30874b043401c82d3074a1e9c1c586ff28410e96290803907164ebc0b68e6d1dea3a5ca478dd685a71ea4169439f8dbe03221c9c39b021a0e4c72480390f4e16a437d8b63262e431c0b68e4d1c5a38c46dc93391c8d0e6e0468d1e872700e41c58e48871f3f848e4438da982347a1c5c59d0f4e3e4c37d877116c61fb424393fb262d0e2642d8b4886f71b7c999414b9ed63d340bc82ad029600747f940ab8156494a1bcc05d01790dde33e845d04760d72114cf6d02fa08a204cc02b054a02621bac41726bd0dce01f94ba86db029439c82508133056c04c436988360da2072c0e51ebd0d3e1f2938a861b023465640ab88a20c3404a830d015604341a78ee7251e42b43a180390de619c42e7836b1c8a3b6c67183651dc90d3e086808d1a7e338c20d8e4500520d3c20d8eeb1db60da62cc887706d2119a1a7c03f113e228c7a588091eda21dc8858def17323692055c30d021a02ac7738039011a4a3c85687430de619c41a785cf1c8a338c69f802908360dac77292c5213a060c4098815102e03e44188893118a36348ff85651732179c3d68dd30d924e741608e6886d7117412a835c8157043401c808d1dce1bf47758c8b1c8a338c69f841b007a0dac67e80ab1dca1644962818308ce205440b8893118a159435191fe81574e646c6815b2216453407c8327100e374c02e80ab011e11e488a436b807a227c4518f4b10123db48858dd3173236321b4d23510090c36228830c866334444608d40865b3db40be881720024912186c30d066204341968edb082e166474980891a7e0cd48918c1506cf09f4772432d9dce0434377832c86cb00a48414363a5a621fa1b0c24120ed0cc618683312b010ce62c88e888663043419c833086bf0b3c148433988a20ce21aec45d245a3d9c115435b962e2a42174c67105d10ce601c8089069e34fc749833906690d3e64586710b220ba47724339805a463a19ace891dca09f46e98f6d02fa3a02198c6ef08a20cb63388ce31d26391420d8047101a2014437888f0802179c014824107ca0a9417b82ad0d96312c2308ee5244234fa194c1eb25c50c36186810d08a23bac7498e450dbe022469f831b9ebe0adc18cc81910de4a32188c0891a7d0c3608684511d2639147758ce30dbe011c184c241101a0bae437903485d3117406c822a85cf34a40f2931085c74cc4198903a85b7022468642c5a7a64c3446842bb8dde10d43b892b3228640fc06c93d5052e47f2020c1551b65005600a8040856700547994297802a1a4a118c015046103c600a80f0850700542044281802a2f2a13ec015222109de00a885c84e700545874271802a4c3a108c015042109a600a90d684c3005475b425f802a402a12bc0151e3d095600a878484a700548e84251802a44ea127c015230908ee00a9180847300548b34233802a3d62117c0150b01082600a8208845700542274023802a008a114d2751025089e21a94e084470a7c83d4221802a22940418ff4843f359c708809f041b307c86241af855e04e2086c1af012a04320d7c1af1c0507d6994906f0f3e3eac2a841d58da6437209cc385030a43dc409883110b6075409c41af9c1251640d7809b03ea48eca2f41f5a8be07d40d7802d041a37fc15790b30536204c42d915726fa36ca106c02d0cee01c48bf9157041a3df497690d507aa176c10cce6105b9083633b814d22fe37ec10c8db3007e105c70b8d671c1a3d7c15b809f00560c9c4098c21001a017470881dd017a14842ce820c843319dc6d9814d007e385c6b38f5f056e4b3c04f802b064e204c2c28c21001a017470881dd017a1484106d1cd1f3d07ee08c933083f30a6c450889f10b63d2c7aa80091eb907d60d78d1683cb19c4378930283b314a47d840e98e364c22051c0151efa079c99d82c924b203a405141d7855e0a6c1c29403216507560058282839f0f6c7e082dc8397335414a41c9a12a04d20e2d425051103762e1824301b906c63c98390821b043465d41af821a022465d41ad802a00d47be92ed03ce2f64042807f0b02008c3c9819f88ea48ba0cdc677173d05c600a867117961bbc5f490c0821b114c0864111807a1484446859f213605e424e80751f7e47ca086d45902e2385400a8051087604440f9810d1c12106c0cd8073033e4a3c8568b0f0f52178472a85b71b66066482e8b471c220aec6ff419f9c26511c70b419b821a45fc028843b022207cc704841b03364a3c85687a90bc20cdc2db85b520ba51ec68a924f1a11066e088810d1c1202340cd4171a8b2385400a810d22fe359c0cf8b0f02e2384472a8db3034f05545bd419f802a043462c86fd0222382401e8039033e385c68b81ad17d21e9c9758581034d06b637e92c7034f37fc0d0c29f22b1067e046810c8337346ca238d1c82e3023468b413b807a3d2c447807727521002088c11128bd0486290889508ba3fa2088c10d00a2048436994591bf6037c70986db0221037e01a917f28e2099c624917b0bae10e410b8b5301bd)) (q (ReplayFast.packedGroup 6 0x2024a41810680b3560408681930b2e01641e1c08919c5016620d810d0326165c2c2803900a23ba476d8c8b0df64fdc02c9399004e36320c9c193071b0224a2b4193821a494c028811f03260d96228825c84d7376c36f8dc484bb3bac36f8e928327175c5ec803d0836119c45088a310b62024a418451020f3bac7348e931b1a46345a48dd280b300f401a845f0bae1a648e286731fd2041c11e826b04ba01640c993ab10090d5e1ab8351032e3faa198d3e90e2e122c5e4431b8df60f2a0d2c5a90df60f0a055c0ab034a05c622983e307ba04340b8831b292648ec777431b807e3b742c88183280e205440b880920020cc467080951d22407c0ad831a8663520c18dd17f1b1505c61f183dd021a00e418d803907ce05c46a18eed06ca0eb20b8c03907ce00e40b88365071a105c01c8309195600b48ab833082e3323c6a081711ddd0f9e7708d3d06123b7a1f1c45307ce094c33e827307c60fac7378ce906e60eca1f5c10d07ba0f9c1f182530cfa09cc20d8029007e3b84737810110ee07847e98807001a05e40be809d1bb205b47f743e788a60f741f1810d07ce09cc1c68417005221dc402888f23e60fa624e811c87cf09cc77043e384e6392a114c15104510f76229836887af534c68543cd9afa37148998e9486d3043401c836922fe48ec6c98e4b007e0f347779407102620544188809226e520c6ec8ce907a305b496c43cd993200ac290825308ba167412f86790cf639bc7d581e1183a237c6ec43c58dde1e9c2d48b6307890f2e98b8cf123950f1698b902b0b9e33c43da8fab23950da61b4923b07190da6086917f06d253e4139808d1a1639541dfcd41226634421b4c03d083604341b4917f00720efc6a28e991b2651cc402888f23e612742308c9902423bbc8998dd90a4e11dc995822b0e2a4082090c3ff0b3a04821dfc10d00720f2c6a183bf100a223c20085e704e619c423082811dda149c2c883c50da61b1c3d68dd7284636421e5c2730612350468591331a220f260b68527275d0ed637a889486d300e418dce491c96347c6338170861319c4377817108c248b20d2c4530349026623c809885b70aac193815b154d0696055810d05b60c2477b81a51c960c6c04a836919d10c6e725831b1d310da601483691dc1069672581a519d20c6c1d9c0951d31069601f841b005245fc6c9914d221603e4403880510123f4c02e9235114605e423381a51bb20ecc84e8eee876705b4290859d183a427c0a2430981560b6c086830907660ed41e4809522fe04946708439195e166420b949301f633942cf8a8c879300fc1e583c9005a0f342cc8417259e068472c867703aa455c23383d11b890f3618d8e90879333441e48ce0879738c472183c98dbe3d7c8488374876b0434028841b073e45fc09283b500520da4028843907910da620d8057234e0da21e4c03f1b163b7c88580f90dfa201491a8a8e876b106c0288e4308721664a498101151a167c72343b3821a0ecc1da809519d50ed67268ee31d3633ac2cc9493005a3bc429082a507ca45f46ca80fb064e056c99f883d107601744408f4b28520ed47b68f6b013a0e0496f8dda876700fc086841b1c9a00a477181011fa63f440be82ad22fe0f246ed90cb074b004c8ab430985b600fc08683a507960c241e680950766339a1e8d0911ed90ece01c809500e61bf461c81a1198e19dc963869b0b9e1e8482f8fab0766118a1e6c10d06120f3418d8e96879b01cc01c835a86371b7c18d435b8f4e16a41c587710df62d8c23187f707861fb41e993bd04e10c2677a8ceb012a3a6c08a83e5054a10d401f8073181239c47a681e1063e204c40c823d109221bc18482fb1b2a1b4c1ad43cb9c92330472680951c621b7c7af881907ca21bc9c181151c590e961d282da879300a46ca8e71229a442c07c81e11bb6201c7e9800d02da43821e1c7a716c64c5a1d2c03907520e7e028839380e6026a1c6d2871a890c260ba86ba85b70b6c725810d22fe35140448ce9083600f40468ef71b263a64903830922150b6e0868393071a19dc8bf83a50f4e2d9434d86d30dfe0f0c1e2839f082e119c454884519ce022416d8d35078f0f9499f43c588362cc41df43c38b3216446a982771e410e7e69e808919c10e361c9839f07190ef62c8902c873f04341cf809507610e7e1cf83bd073e45fc092810d083600f401483c321060f140468d40878b1e9c1e243c3811a34f21cfd17f024a04341cf8ce119d633446738cc7195e1b7c37d829901f629fa1cfc10d083600f41e380290786420c1cf8ef0878745fc1e1880710b63b8c733915b1d210f1e8bf81250f4e04341e2c59f233205b40148439078a16640808a8c878b362c73385a51ba10f0e01e841b008e442c6c143bd811a025465543b1805a02248ab8d4706f734ac6048d2506f634421cdd3391ba10e361c98e49071a106c02886fb021a45fc0928e4d1c860e6c21c81011c621b7c54743a78a42117c1154393821a0e4c33b83a716ca0ec433b87a70d361b4c5b28039075245fc20d803d077a0efc40488a30ee6119a1dfc03d0836011c8858d84877b45fc13b83b31a1611e488580f9064e056c403805d011d0ece2ce82d304ee19dc8a28c1d0f42473400e81ef222a1c9c1d7c35706a2065c2be43a78cee0e965b28e4887270e4c1d283a700720ebc1d8cd43075b) (q (ReplayFast.packedGroup 6 0x2ac08680890dce126466044a39a4a1b9c68f8499848612f21fec31507f9086635e871304310ff617383d6862b077c1fd810d1eda05f4409883121260fec0ef810d1eda205444991f7093a205c8008813106205f403982e103ae0b9c18a80ab01360f940a89359092606d42c2859907fa03d424c86091b2112666d692311b4d0ff61738d70862b00fc1738ff1081236546c782731b25077e22981df1bb2077c0eb817301260b841fd901307fa18543738315087609e465b824b004e3dd459c84978de2376a1fec1d702e6404c0ef83fd092e01c401280130336375c6dc808b0dde09046888b611bb5125e04583fd03ae05cc80981df1a2236fc95d8db887fb077c0498cb683bf077c0eb817301260ff480982b58dce185417083fb04f2331415a43fd83ae024c0ef861507f610ec0b982e1202609e418a83fd0496055455143fd862a027c0eb81732026024c0458cab07fa331c01f90b30946330218ac1d7012605cc80982e7195e00f424b808b1a164ae42618d7083bf075c0b9901301160c54262809303be09fc6748d451c96009c5e984c70931132633e825283bf33a473781df1a890c5604584c503ae0c5433b83fd16ca350a1fec1d702e601c40098677052a0e0414882ad1e9a204c418815520210c56262809f01260c5469284c91a3d0c5618a84c5013e024c01f83fd2166204c42d84a1169239321fece2d1ce2331c36f83fc862b13140eb817301260c546928d1f013e024c264c02b202e32aa18ac273025e0c547248c6717fd0c5601f809f00560c540158e6b098e331a262c1d702e6404c04582e71a16024c17384c50992130c65a8d6f17a636c2261c6770985132633e84c2898f0904a5c44c383ae05cc04982e700e2004c14882ad09863d32262c09305ce35c485984c3902a202424b44bd853200ac8ba8327070a49cc43444bb9eda05f48254117870a045a25bd249234912be013803d0b49129622e825f0cfa072a0ebc45308a20b9c6c68dd307f6075c0868059094a338c77480951d260c4401f84091fe23b940f28eea894b00f4899914d22a2520c7728d3f1dd6201422f888f0802114c2f391791dd1075e049845119c6114c2288ee9012e11446e98e93094a39a404581d71a7d129601e8dd305ce363404f8c8b191219dc2528e45202605340d690871a7d129674982e71b1a009c7fd804703ba20148658f4b055a3d340458d3e8947204c250c02b2351126667483ff1c963bdc7778e6f244a117433e92be892f35ac0238cae8677079c0cd420d807e0832191c09519650c5685981e125b90ad61ff843b1671078e0458d4483bf4aec72540e197a600a491282411ea6201c40283c1062a078c0ef88491e96223c0ff8f4d23e6100419182b50eaa038419d449382fa0e140a88134881344742c88f4b113e4692173d17f05cd0f0e9b08fcf27350b9e1fd840905ce106402c809307f60992173c2e707861144248c08d1a7d121614f81e123450f0e92982e708a234fc7498c8b1912121420483fb078639148098169011206b46e9843b19c639a41c2824b05362e2c58a8bbf110d0f0e1fd82e71a7e022c08684850dce090c81a886b101244341e1448585ce10241fd805901163552240c1e71ef6072c042822a81d306b433b81e701d111ee1fd8279087611ec1fd810d0dce118c66083e504962cb459c87eb166511ee718910d19a1118e373833485cf0b9c92942eb85d6229a173c46308a200cc1fd82e700e2025404b8169021a11ec6e98f6d10262054418889316163bac95881e51cd24e74772447f85823cb479e86c888f7338c6e98e45005205f423bc24707810cd6121903485cf1a14097846308a201cc01983fb19163a4c7f88eeb08ee3914809814d02de05a4086809b1ba60cd405181d705cd11de74986e70066090c0388b9902de51646e9903523363db2231c45108123b9a227c43b19d204b491f444b8ce21bcc86d845d1ba911267ff8070888705bc8c4443d88a234fa216c45d06d617e48bb442b8836338a12dc45d04b5107e295822a881300cc1fd861500b205bc03843fd97a60324692411f807a009c07c811f29050dd601a8375011a45fc8ab80df08a604346a28ce9083649721fac8310261037e37e80de86eb0e4c08683e706ea0fb62298d4487d7106c655437587da0fdc1f583f508a63bdc770920706e90fae2298ce907d600f44358809290645fc6c943ed915221141f683f722fe0fd422983f99dc20f8c6c943f5806a455c8bf83f487db0fb41fbc4531d310fb6453886f07d90fd68e3845307e333a46c98dd922663bba1f6c45307d70f947378ef7240e4e0a1f3c5d7182d0a8e6e88ee31692399a0c9d3911ba90166055819300b108a6151822887c716641e3419388a2064a1eecf4d21660ab431f419383263b9a12dc52b0cf608aa0c9d17b24a5047e40f911e80b302ac02c84511dce494c01a810d023e175c136825b219a40e49ec8613032616645b48eda8327025413685d704b600d481c90cd27b2184c7758d3f1d2600fc9678415082e19ac3b88eda823f047c04d40598156016422884531dce3bac08683c3011a3ba42eb8bd91d26064c36f841b08ce39a41e5c8a7071b21bc9c941938b223b9202cc0590155041e0af83e511e90166229958100b20e3408684170b32494c02885d7023e2f64228803d04ba119c45088a310b6) (ReplayFast.packedGroup 6 0x18c03086bd003e401c1b890e281bf045c22981d708a20b9c1fd805901be025c0868ee90922515c6c69151004e03e4775909d06cd037e02c811708a604bc0eb845101be0b9c1fd925320260594086809b19c63a4c6458d8d007a442c373824b035a2034734886f26d9016608b81d701be0fec02c81652025045e22883fb08320164049842a81bf0fec08b841b0832037c02c411782fe114408b849082ff045c2288d3f01121144a68817f0c2a09e466184531dd23a4c30a83fb08761b9c59c8ce3288e1bc4775417f822e0fec02c808b0879047e2c891a4822f0b9c1fd8117021a0164228817f03be0254722811f1dd6454467141df9d263fc4775417f87f6045c02c8453021a114477480b705ce05fc13e80951dca515c6c680f9004e42720bfc03f016e3ba4749827d02f71024772411f9b52511c1914117812e037c05b81650382045c92980710026432c1568f4d102a202491294d0822f114472292bb1cd1037e0499456816f114c06f80b7022e02346884117822e037c17383fb023e04340bd817f041a357a0bfc0df1bb20fec08f810d016e045c01e80df05ce357c013948301f2201484e844a82f705fc1fd811f021a02dc08b805101be075c0bd802701f23f4415681df06ea37dc6fc8f7d245236fa0efc3fb023e043408b803d03ae037c05b817f02f6520c402888f23ee127401380f91fa605e47e882ad1016400484e812f075a31446fb8df504ce1bdc129830f112a3f741f08df10b0a4cfa0bdc2e702f6358a0bfc3fb023e043408b80df05ce02ac0bf81df041b45446ed41df9ab6511c6b2417f81be376491d81d6823f025c05b4117816e025406f8cb6816f02dc6e280df88a6037a088c095256208a466340df823e0254088817f023e037c08b81d703be083418691511ded08360eb811701be05fc08881df023e0b9c186803d2906201444791f3093a04741f841df829e027c7b6914d041a20546808893161647dc1f48d06822305fc08f80df022e075c1738b4105ce04440468d0e82230b9c7b68813102a20c44048893221a2c2c6b78db1256204446bd939d1b5505fe0bf811f012a037c08b81d703be0864046809503be0894184d1511a8d089604a81df1955086604a81d7011a09cc1df8caa83bf3db48a6881511262c2c91d8cea82ff047c173817f011a342a0bfc0df022e075c1738f6d102a224c585923b1b2904862c891372492119a08fc0b71d32045c05b811f03ae054406f82e71afa027c08d8f6d041a205474a889304e62c2c74d411f822e037c05b8e9905ce02dc6be81d719a245441e682731d35037e0eb81170242023408f8d45023e068c1fd80ab012a023406f8d42823f068c1fd80ab012a404c0a68f6d02fa204c418817f023e027c8a681311a060e041c283751e5a333a0bfcf6d102620c40be81a307f602ac04a9013029a037c0bd809f229a04c41c0838525da33320bdc3fb034602ac04a80df05ce3642090c0b71d32045c0d183fb015602dc0eb83e71d2d045e1fd810d022e33b40eb411787f6043408b8121012e02dc0458d2a8243055404f820d0242025c05b8e9903ae05cc05b867700e23a5400991cd1f9904860eb8173012602dc090809702f633642578e3a82f70e140aa809f041a00fc039817b095e38e47e68273168e0b645588e3c82f732fc66b829f22b209cc66d4121812e396208bc2e7016e0fec08680971af902de22980b681d3185417082791982090c22740b7861201441fd81df021a075c17383b1016e2bfc0748dd91b260fc47708151022e12ec10c91c71cdd03a602883fb03ae077c01c810d05c20b9c809814d013603a491d812122a239c408b8dda824336542108d70816f0c241d880b703ae00f402881df00720fec08682e71de6364c1f89483101640041fc812106e9047e1738d92816f075c02881df00720fec08682e105ce404c0a6809b01d248ec1f38dd7007a0f941fe809f004e03e408f9483100e2014405805d001a223c18b9001016e47cc200834f036a0c943aa822502fe05ec43e88f087fb36bca478d7887630c2402883fb03be043417082e701561854373824b056a10ec13c8b390762357c8a88496876301441fd80ab0c2a10ec08682e704960b84028861504f2014417083e502a22cb4551905714e22c5407c82a51ad50c5681283c686130c2418a8dd9196e02241d88d111fe2376a1d8c1d707f6077c08682731a2200fc2048dd4862b0c541848dd903ae0f9c6eb43ada2f6375a18ac309196e37640ef83fb015604340eb83150112344218ac03f1fe210246ea82731bb50c261fd81df03ae0c541fe849906120864943810d096e185401c80e9011210ec6638ce5070a0a6c1d38791171508666a281d703be0b84173809b075a079c976833b0cee3df40e583d52612086411743ad87f6043425b86e705c234946a0933304e63022184c1d703be0c541fe849900720c241d680e9250d0eb66a286091a850c260eb81df062a0ff424c83b1250e00e404484a306120eb2251c3fb021a0dd4682948f19990ec60eb81df062a0ff424c8d4503ae0fec0ef810d05c2026c1d8917b1a8512661fd810d0156126425184b7097a022415a44bd811209dc67244b78b2212dc89b44a389320fec055810d1a8a1b9c33b8d1f0056090c1528327206a21a44249273211207f224cc3fb0156043425194c907f6)))) (q (q (ReplayFast.packedGroup 6 0x794769912323f2382c44b8093101e218466f401b8de2007a00ac01500723b5200ac2f505c200e41fd80c7005a1bc417a80370ce20c948fa92c700e2474c97e87430bc24bd400d871d0b6a16dc9848015027a4964011877500c2018c21f4325807239941b98e40818f10ec132827904d6031c58a42f580721bc476a801f80723b44809814d006e01cc17083fb003e0d3c21d826501362e740b2832505ea0cec1768b1516e22efc7d4434f812619c434c85d30bb6474c809814d006e00e463f8e0b06d60cf61888ed2803f404c01b807305c200e400f809b02ca0cec19c401fa3a619c41fd833d1fee411c16691871732007a19ec2e100720c22070c0e122090ce61708308806f1a1401b4325955207445c74323845609549834317a5fa0c32188c58b1d1107c629981f108ea008a186c7250a661c5c2f042e7814e029429942c9814a008a15dc6cb1f4a0b52151d053108223d201bc0370591028e2c5902c806f00dc01c8ed6806f028c15d808d007200dc04483fb054500de338846100720fec01b808b05020224173843b04ca1bc4916869923a6176c2e98e2b0566095439387c50f9211b42388b93172e14547928e1a85770aec051803907f60c3414084610116022418e82b4861b0224151c43b04ca09e458a826b861a337a051c2bb062235141358311007231046978c43006601c4151816f01360a940518d22862300e476b803917b60c22186d46b1d5a091c71a43099cca0a6c74742e7867a0d2413d93fc85670a041598e0484d709ac15dc08d059109ae13582bb059300e469d42bb80723a3c15d8bdb1dad0aee72082991cc909ae13580391a7600e476b805108c20c74338808b04560ad633890130de248dc3ce922d0d3248bc2978176854734bc14d8d2684d700e469d80390112337a114c3d90fe9089621a87710b524f3210cc17902fa3fd46ec420d890e3e4a0efc6710de21b1a0bdc1d317d905c60088540827719d420f411b8ce64e5a088c59101bf0bac23340d9911a04740bc849d293a3daa05ec48d016f16a42ab40ab813e055405e404788ba036402340598ce22d52023c6ef0ce211742d18c4b1d660aea01cc3fb05ce016401c8047006a023404b9157012a043405b8415083609941f58cb728e20dd40888ce8808f00e4046813b05ce016401c80df08a60fec023810d0156106404a8615087602dc08d8cab0612342a09dc2e700b200e406f845307f6011c08680ab0832025430a843b016e046c0468e5507d9046e2938095023605c440a813b1ed505c6404889324b63654a0c8cea823700fc08b80951caa33a41ff8e4b1b2639bc5808027158a44341238484822f01c4009905c81bf01641fd817302da02ac20c80b6808f025c01cc05907f6011c20d8419082e00e45818e9719a23a4406f808908a60d6c74c40df8072011c1fd84191d2e106c6688093015645ec1fb4039808e106402c82e707f6037c08d8093021a02ac01c901302da02240b8403988a60164023841907f6046c04980ab021a037c20b82e700e6404c0a6816d02f6302408b8813103220c442d886f03be00e415141df8dbe09ac2498e708073024c08681df00724e4c7364039812604340ef803900e64e4c1ad8e6e83bf39c49998dda82f701cc0a38ef51de636446eb8f5f25da05f404f881307020fd20b8cd4706f6350c0a3c1e7005a09b410b90070bb20ccc730833f05ba4f2c82790848237037c0238419083601641fd8ce7023633b41ba411b808e106c1fd947f0832339c61c8059015605cc2298bff19d1037e023841900b20fec06f8093021a02ac044811b04e645ec8098d431dda053419c411b85ce01640238419082e037c1fd8093021a02ac2298d451b263b8477983dd0ba2204c418811b1bb244dc2498eef099239ba08dcc992655045e7b690b31b7d037e0238419083601641fd945d1872339ca3f80df0d0a45ec1b481730b56529206fc047083603fa023c04701be046c08b80df00b202dc0b682e707f6404c0a3808b021a02ac6be8cd122a23a6a0a3c04701be34aa08bc0df008e016405b8527022e0a04695411787ee037e02c80b702da4b6402c80b702da404c02c80b702da149c1fd80df022e02ac30a87a70aa616148d288a7114621bc404847a81d305b4293838f0aa5037e06f83fb028e022c05586150dce03a413c843b1c51037e06f8059016e05b496c8059016e149c1fd817b01160a040b88453056905ee02380b705ce051c13e817b1a1634f46a09099195505ee05b80590792051e02383ec828b44742c8924c822f045c02c404780b202dc0b692d9008e02dc02c8073022e026a09dc1792919045e0b680eb8a4e43c2070c819055e521a023c059016e05b496c8059016e05b4809804708a60ad474c4047808e037e02c934f016d011e17384531b263a6467480471dee2f4c725404787f602ac05b8059008e037c77790991dc1011e0138059016e05b429383fb015616ac2a8848b090e51d472583ff193209040239021078220141158179027605140a382a50d863e1400e80e10b8216fa06fd3a304a616840c480eb1fb9016606f809501be11441888059022e11440bd81de83af079c7be92ed027a0e1c0bfc0230087010c16e417b87f6037c08b81d724a6024c086805908a209f4749803f02f5007e01a90130c2a079c7fb92ed059204f409f8023045e) (ReplayFast.packedGroup 6 0xc9c5c087e317090ba60c1859101ad0b06377867108ba48b4115852907590a8e5838adf05e62bf2071c00d00c6024c0868095010e1a140978e8d1cc631f415780e305d23b1a071c685025e060c2c88079102e40041e292451d89021e0498685025e018c377800d010e4b1c5f885d50b9e0ddc71f8797005a043404a800d1d1a01c40a68ec31d8e16640c180d7854a0f9480f883d107622047a583b9017e01e2043c00d1c7e024c0868095001a0ec415182730582398c0718ec7055e021c0c180791b0e205c80080d6858302540068e8c85470034746810d1cc63b0c7628593055e0f940af92511b9a09f418e8ec68037165c00d40d79d1a0f8c76140638466003469c800d1c7e003404980d700c6114491d8f0280c70034746802d00e2053408686e704860a948ba886708a23b14139915700c63b1a06bc0d70de60b04865948103de3dbc97590af0f46178206bc00d01ae3b02119c00d1d81035e049810d012a003433883bf01ae39247198d211c5e1b9c15783e5232e4ccc0c18dbb0466394206bc00d1a72003404a8093021a035c33882a31d4a39e415783251e0609cc78483bd0792378a192c3e50b2e4a546f182331e120c760c1914924890c461a083f28547024c0068095077e0434731810b04e63a3418e8ec681af0254049800d077e035c7278d491d3a39cc77d8e1907ca090c1578aef05ed035e0068095077e024c08682a301ae39247198d211b7638bc3738bc481af024c0868095001a035c1b540df8846037a06bc00d012a0efc1518093021a035c7528de31cf23bfc1f28151055e522206bc0d704e60c942cc842306221b9c12182eb23490c4672d8ea3106e371a06bc0d70dce090c81a8869106211441888dde877f0ec4719829b1c5d0ec614f82a51cb50a8e00686710466024c0868095054639247198d211c5e394437383e5055e060c8cb42a3801a024c086809505460dae6968d4b1a9a1b9c1b3c24308460bac9af42a38ce208cc086800d086e0a8c1b3808702d216c460d8ac302be3b121b3c00d054610dc338823306d6149c0b6837b1d920434006836702b60c9c55a436b801a0a8c21b810d0b62306c5cb43679afe35cc18e8d98864b3a7c73a8efd063b1b9c12182af18150c462498e768547482c76441f183e214cc2388aac821f003408540e39cc637340d78ec681af114475040d3855a016205fc2ad070238da031cb431b99011e338845d230608aa00ac09f19fe20cc7e2400d802a003404680391a7600fc006928f0de642b43a18b090ce2173c1b5809500720fec91d80631c163b441b38ed30306057c17a8813173220c40238dcf28ca04d2035ce1d1e2a52b46ce4063812e0032023c6f3058211fc7968f3d27f22b34a0594e7017e0c3a006c00d22f6005691d8014803f00d4588831d00c2095a006c0391d1e01ac91d800d003e0c9400a803907f619c4031823301a636d47208039008e0f947678cdf021e00f401482a281a719c422e822b0a521bbc916825b0066022c0b7921d1f621a5c21687470e8a1cec21c80d301ae199433794bd01c501ae01c8e8f24760054006868500c64e64592867108ba1bbc91683ac80c748ec0068443173248ec192801f0072026c5ed8ed30072382c73280a31b9d007e01c8e8f2476003400f816925b1007e91d8093002a00e43388db5003e1174115852906220d3c01c80471b9e00fc01c817d28ca0722023c0391c15007e02380392476024c6da8325007202240cc8d3b0b6200e400f8063054a3b4c2c3836915bd011e01c923b002a01ac63f867108ba1bbc916804686231bbc338845d245a47d41d6406b811200e469d923b001a00540498039064a046421a8db50dde01ac6528ca71bd2387c7b6817d102e40049ac85850ee233f4244851e80d700e404983691ed6204c45d883100d60c446d993951c0101ae08c80930dde4b1c0cd8bf100321e5c9b3806b178e11e429f858b1c150eb612d8fb121510dee19b874d0f5215521bac897101e51ca1b8c09d236d0da60c1950a86cf382c88e8ed280c7018c70d435d90b65042058c241220a4ae40588814865b00e466f8e0b007a2cba006c039001a3b42140c25b06b90036006803905023a3c1b4837100720d9c1968ed31e8a373a196c0150dde19c401c845d04b648b4115852918fe3ec4963832c86e300548bd837086cf00541b4917b007e1bbc01c827d06e20bd40b283671cca4b1c2ea833702c22f3a1b3c02b007e00e488292b9102a337c12080b18162015219ed10321950a06006836901260a02196c3731cc90a0601c8281007e373ca3b8e0a850300e4049827d02c23a3c19e8e0a801b00e4196828106ce0da469d803906e200ac66f8dcf1d1e00f404f8241001a201c02a80f90116382a006c02b0ce212840068e6503ba0d7a140c0391a760054377867100721184140922d0a5e14c463f8fb10d310dc601c8e4086d300e46c4436780720d3e0448d3a865b45ec00ac015064b00e47684037805211da00ac015012e00da0f2c185039100de0f28015006e00fc01c8e0b23122e640a68dcf02fa07241c08f2d28c9079600a803707f602541328097007e00e40f282f59b12337c70594b11da5005600a80391d1d031e7ff901280c73c347928e88803f00e47298dfd1b7a1654196401b8306491200ac0391daa00549158037007e00e400d8ecf1c82)) (q (ReplayFast.packedGroup 6 0x5ec5fe839517c90b060568022828711640a19356849b0f6494b8886841f063410741f18eba4c620efc459263a434a0e9c049187e104c277844082d30e8c1cb8be282870f7c1ed86cc821f140422040efa45e02d42448441081902c637982c300fb1ef48c8406b916a110202cc6f3058646441e9830e808f08447c8869e803701640068ec12476006c023910100d60b8c02482f280d71bbc22c86710bfa3e94880852d0a5e050c1a5834923ea0932023c0592202116400d86ef0ce248b47ed82ad227242b495e8b09058217542e790c91c82373c69d8e651da60a7c09c401b8036016466f80591c8201ac59380ef00fa006c88086710162072c04d801300e206fc0e9804722020c5c17440b1821e016403580ef0161043e035834701df2c9c07781df021d03be045805900d62c9c5ed801b04d6077c077410f964e2f6c0f8407d964e016403e910100d60d640b2852f0a62006c13584590ce20d1c0588071001e004c86582ad021e1054205840f0c061ae439392f7258d043e0148d3b016700ec5b340b180523a3c69d8e650162362203ed10100b2006c0358bdb011614b413580ef006602cc0b4807c81df00a47698e8f1da2382c73283091b12057c2c583e503c20c9c07c81bd118607f2035c0591c822c2422c928f04aa42b4880810f061a2c24077810f00b20234856928f0e86116433886f3245a440400d852f2192059430186cb0d8e1eb43e283b100760ab45cc8b091da601dc40b88c500d61054590849d0ace0c040c1843f1c4101ae01d802905ea01aa1d8c0591a750eb67f091fa835f0a6c0d74323802609be323809a80b348ec02c414384de050c179426fa202012413782e284e70f942c8827283e301248808459003619c401980b3062e0c8c0f8405980b253421bbc41509364f721b5c0f900764552087c67108ba1bcc1bb405980b2043a0efc6f103bd0bce88084590ce23f6c377836a82874404297853108b219c4377922d1f624b1c0a1869685d31bc496341438f46050c86441ed809207b2137d1010a5e14c498e86ef1f6247120f6cc3f09ea104a02cc01b00b2515a059c16904dd01660598685025e006c0f682f305d20164252809b002601c40e981bf008f15f402340598de201621bbd22d008d016605982f305d21a1409784590ce248b4880852904b601643dd86c71852180c16a8727079e1e8c9b287ee85d31bc417981ed0166440422c867105d23f6c1b5c5fd05c608d400c819b05750ba60f682e922010d6600d809a868f006c19ac033089107c622c81f0864b389c2c48c2685e71bc4179431d80924e2461f42f3a20207b402482e30d0a04bc0ef910100920b8c174c31723890b8e22c85fd1832104c3c68ba083bf440422c801b0ce21eec0ef860305021e8c34b873d0fda168c2b48b5685a3059404d41ed8de207b2137d31d009214bc296845904de4324902924308823cac277933084df14bc298852d05ce00cc87a8aaf297e51a20f6c4590ce248b4880852f0a6214b40598685025e006c34c931f1f621d0c13c90c90b6a3e9436586c70f8a1f2c1748049240a0b44921844109de3cac25882e306b20cdc1bf40b1807602c20a1c4590c0616fc0f682ba8167006c059945681df116433886f3245a440498f82550d32011c046809700e2045c7f0800f01de14cc1868471270d03be3a18459245a43242da92431f4a235455f80ef028502ce0148685025e116433886f3245a440498f82550d321d0c023808d05d214cc238846d05e63f6c2fe94a104de0ab460c84150cae1f2421e8fd111ee02ca179d1010d0a04bc22c86710de648b498f82550d321d0c023808d062e0ba6338922d0d0a04bc29790c91f6216d436582ad087a00ec03b881510122b2cac0427da1924402139c34705fd08ce20286c51591070e01d8aca8037022400d40d39b9e44dc6c440878dce108c9af401ba476006a031c1af1cc9006e0e1801b00c6479422c80951d1e3b547208d3b1da2090c1198dcf02a60f940438ed322e23b3c2ca80d324a1021e0a9817d0b16021a119c0951d1e19c413e8ed302be0a941f281830b1606e4421883b10de21e417f82f70aca1b4c5d941c38036070a08fc83d107620c47a58fbc81af10c47a0401b80c602548f28093003610f475a82731a2235046a18d171a3e34ac15285910302090c3739175275a4d6200dd23b0035021e5a1883b26b1006e03191e52b02024c0319459012a011400d8c1501ae45c404380e3884602ca043c0e31142229c44f883110de3d2c0e0811f02fa021c099411f8dce0cd46dc40e388a23b6c9668e9281af035c07181c71152211444f81830b222d0c0dc83e51b89006e049806328b20254022827d0036035e20a8f41093a071c08f88c710de07043738451066a391200dc27d0126516404a80e31152211406b8e451c8e006c71840d7812a024c031945904fa038c44f8879114e21bc22c804501ae10c47a0849d0466047e0c185910ac5038e2288ee5023e3a4a06bc27d1836035c453889f10de3d2c43c80e30467118c74a40e3830601e42b282ad0f5a1bc48c840d788a246947494087800e4482017c02f0591018e119800d1a72003471f80630d0a04bc04383c500c6024c342812f0582038c5f886ef258e17540168071029a0254006810d0f2e3a341748f010b2e0a941f280d702fa37845cc8d99066e) (q (ReplayFast.packedGroup 6 0x94206ec16d1c16337c1108d8901f2056c53590591581034e0b685271c160f941548cdf2026390412082b501a6538c17f40d382da404c72085271c160f9466f8c8110d621b4404900101a63b0422d903126563b3c2c78101267e06ec8dc8d8881a7337c014832d0629018e229830f003e09340458cdf1a76034c6e780dd05521b8ca728ed500c634ec66f8dcf0a4a20544498809007616b463f8c8102e6404c08482491c82478c2a98ec1022651cc3d283c3090e07d43b884151b120cdc2fc827502aa0c9c55b40dd9b9e0aa403182a91b9e149440a8809103221bc01d85ad18fe32040b990131c8200a41208b5f0606015417f8ed9055a03d41f081090492076c2a9811321e640640fa40d399be34ec2d681730a4e4b9415480d30dc6539476a838f0a4e16b49728797007632040b990130cfa09247208ec1022645fc120932b1b1207bc2fc83270b7e17040ff8847109a3d2c441807702960bb41c083b681a7149c15485ad238611e49728cdf1a7600ec0b980d31cca029403091c9055e050484080e122fe05e404e8f6310260e541cc8d89000a0de2069c2a90b5a4b943cb8cdf1a7600ec640817320263904178824116be3b6433e8249022645fc9958d890bf207bc2df83270b8209f4347405982da149c60e85530f4a505c8e4404ba6d6012a00fc453069e0c3c1268093003e00c40698ec10552016437180dd29c9034e0188e0b030632047b58813102e20c480082a9062e3b3c02c86e329ca3b542e882252656034a02cc07300b1007e70581831c820a9c00f816723ca3b64a7182b707ca465a0b3ce41054e01cc76a86e302cd03768f28ed4803f390470581831d823dac4098819102e2374418884910de400406e8ed5062e3b3c112801f1b1205b489b8dce862f382c2c783c7062b45fc6c4401f886a1dc42d4801f0661095e1a88c0718e6487a03ac36900e9059e016809322ae06641b48ae280c31e7c2d6816700c23c7428581da80fb054403e422984da2eba03ec11f26b10186a9e8228803f00b421a87710b5201940308c072462007c12b807d03ea34cc2dd866481bb1b8c06e40a582e616b42938c1d25ca1e948e480a5282d0c3e941925328850c366ff8e2d06c2399a17ac08923ca351a179c459270d0aee33e82cf1fbd007e28f801f0a39044e7608ecf02260aea178c279025a0bc2141c4331e464994a5f8282803f11ac00f42f19daa3904172c6e305c9037615480dc85df0d0416e42e98486170ca4f42e781f240ba172c5c324a901668ab805903322b8a171d49508250b5640890708587056c530428990b60784250837105110aee1ba8a96856b118412f4275893a12fc201834306a6179c13a866c856703ec9d98cf280fb007403e42a382fa4d6214bc599062a021a126c24d1ddd0a069e0827d90a207fa13dd28d275a0f1a12ccedd084a3392126c4531da5092622c82338212097a0c6c4511e0d020e0b6852725b23f8404d8b4d031a020c11782508423056c367410b8072042a105c0391d19077e0ef915a83db0a9412085fa83d3003404041df90c61aba079c5d701e5072ea908f68835b168c9c7419f8f2209320cec6dd26e1062e8fa81ac81df10bc077407d802201f2074c67701d102d63ae80b482f711340e5416988ae4eea0a1c45b03d904ae33e835e8237174c08d40f1885e062a077c7af033902c601a8b728037044c66e400d801a006c91b87a7286a3b12053c10d1c3101f6239801f81e212fa00dc01b22f6007a035ce910b1a3a5200fd23b003d01661b48d131a3101360268d411c2205f46ea404d86d2345c0c08d108097116402281f108620134968401f8036007c04994792202116415a801b28f20b8c91b8459008a07c48808255033e48bc105827b08e2019c7a0401f8de2006c33891012026007c0b282c3208e025c17185db02de077c3428b25039a022c8e081d1006a116434d8255245e11d4238846d20f20aec0258b53042214643fa8a93080e1b140358edf1d9e3a4402c8bf9173a0b945e6404b803619c48809013003e059416190470116025c22c80350d0a05bc1718b250bb6077c34d8255245e11d483c82bb08da11c40f48281039a06fc8e081d1029a003402587c51fb21b3410982ad05aa006419f840d0ef2130403e8ef91da60ce456e407d882a0ab40a680b11df20a6c03e80ef0b123a1c6658d771a52009c05340ef9b6e3a1203ec29b02f601f43738e8a81632b7477c812b0dce2c6c5d48b8914fe2e9412582491679029e12580b280fb0a8c11982f105de2ff2025c5191526012c035d3dd1d9d012e2208edf052e012c76780598dce3a42025c16917f1007e00d82e30bb6404c0f4804b003e026c98e827d02ee1bc400d931d05660124880803503d21164338869b0286095491782e701de11c483c8aaf04222be40358bc68097006c17185db202607a422c86710de64a3c584922d04aa09f43938177014e012c1958211016230d2025c01b006a176c22c928f04aa2c240f486710de648b439380a720f24404236847101aa012c104840d00b201aa025c4590ce21bcc91680350032012c1098259060201f2171c6710de21a6214bcb8f17060e545c5419f88b201140f88031211a008c0cf910084f700c405380d508da0a5a0efc459068a0d540ef81f1066609ec0079004858706c43c9930a8187030c008935a82f7) (ReplayFast.packedGroup 6 0xec95e85fd22fe39bc6c98027012e385407c81d71bb208940b68ee1166e404c02b8fd31c96201c0bc91bd0941075e8a69133082a49e459b416785420a2205dc15102fa44849508812801f023400740259b7235ac6fd91331c8d006e6df8d711bfe44cc735400f88a22c2400781e302ce00e476684531d9645fc6c3802504ca0d6c00d4025812e043407c802700723f448a69229213a3f4c1568dcd02f205b412b400f88a22c240128453001e45fc05d8d471b2a00ec04b80271c2e0b1407c8fd3084e3bd407782111de102ee8bf809703ae05b41789013043e35146858d171fc203e45a68beb27ea02ea10fc16d05e2149c10f82d301f20c5440b9001062e060c2c8815b036d0c5e9d78eee862b00ec7d18077258a42c40bc82ad04ae3bba169d3af1b25087e0b68527275e38520ebc09722fe065c02681d71a16344468b91331a81075e01d8fa31026205440b805d1062202480088c503ae404c0a6821f05a603e4a0c8315036e105421394710f0d0b4e6c98c47181d087e10f8db283af075c1698e471b7244cc6b542d380762b2c1698eed1bae44cc6c842d385a603e401d8317042316441084317a03a375218acdd9226e3bba169cd931b1e357c37e8591274e1eb43d385a92051075e01d8db31ace055410f400f88a634fc774803b012e383c18a8b991b1a009c07c800f1dca2a94108400f9dd64b2c33b8e69057242c49148819102e105446490012116126c2f3800f03ae1ab4038817908ca0b4a18ac0971c1e374c0be914b1026205c418884920020c547728aa50dfe30549ce8133262606e4734800b00060e5c1ca833b258e454c72243158076025c7078dd322962054404881310b620c40be83151c8a404c0bb9013029a115c09d8c8b273248bc09a88cb298d0c565658ee70dfa457400c8dd30336512473442f182da149c9bf8457095a167496591f11fd245948b0419788ae12b4290835704c60b04077822b1f920f7c55c819706a616e213ac0f90b220a02012c45108a60bc48bf80251a8a34f46858097084a03f40928d170b3202ec01a901322ae34448998d4108ae061c09d8d2507220e145448a870a964c5422040bb812e345c6858d1f0176149c0b68d1f1a160dec16140bb812e345c6889133013e3504a148187104a34943ff9448804b45fc04b80251dc63b847068d8b0176390c01a91571ba2453420a947127b902ee13a816d1fc246d45a6838102f23e8c409885b01760ae40f0828a8177149c05d8e6684eb37448a5881300ba4072012d17f062a009401382d71ace404c069859922ae05346af817d04e90c56212917f062a034c7e98fd102f205f418b82b924e2376a18bc17924e2376402681871b7d0c562128e151ace385c58680fd24523f4c1568dff030e432c1d2804c85e334fc7758ee91db610941788d8d004e2c3407e9229055a39a433b90cb002601c404b814d1c1e44b48a68ee52596374a178c0971732305470785931ba60404173c17d2252452a16bc029004e35aa169c14d036d083622d852105a608ac10690ee84c3116c024827109664ed457c41818b2206040a88260858b05e40c182631de10b062ce9276856b398c1318e6a85031b6c5988bd080c31d74030427d8a4e152c8e44237a19600748fd4231a6f6116c024931d05ae0d0411b84131f1608c213ac11f036d08ee22b823a84c304040db883d107e20c44048133000e51ba0a4c2b90a5a3fbc0a481790702522c889425780e23f840098fef219639aa126c85b26d1089e8098d1e844b1164a50842f0815075e2d194b4838735140e18ef280cb1bf403240cf8572331a032c26713ce2d4c624405f8b461dc421a91710df600b48fa92c704ae4fdc2e787210952033c28a806508de089c02f906281e71bec3b880f283231bd4052402f88ae3c8c25a843324ca0114300802f032252fa0bfc15f0b160892072c6d901c9030e80980311efa079c0eb81cb2a4205dc061817e8493090c2e19334844b060c74094d8844323a41c380ac83ff3bc42c68ee283eb0aa419382430b860a02058c7130e3e177405841ed80723b2a0f1c0391a71076e206926b058106ee14d838516d9061e22b826082cf00e4762414b8dbe1b9c77a40dd9a5e06146e440a5803e029474c40d7808a035a052c01f02c5018e74b84231d2101863ad8410803f0934187801f1dae32a40308e150b220f9401c8ecb00c637640c083bd26c6054403e8e6f107a20ec6a2883110f2012489b82c51b263bdc0ba86df01b9018e76b80391d96326429380a50dbe044c77b845904be018c04d40a59c2a16440528ee102da385480983d11c960d8467440a582da16a48bf8b01158d018601c8ecb00c2376405286df1dee092473781af03c502960458d45029606bc737406180723b2c2d68c990a4e4b943d280610dbe3bdc124902326fe0292030c09319d2022c6a2803b0b5a4b943cf8c1d0a4e05cc64c814b1cde0294030829b055e03849bf8179030e46741f090230f86092c9968ef28297024c67481732026092472581ed1ded044e36f86e71dee479477940d381f2034a00fc453003d04262d481f481a704046c540638a4e116c115816d2696083c33c825126563e2c9d28af8803f0934187801f00c6382c66f809b07ca034c6e782e7062903765609055153d034e70583e50a4e4d2c0b680d301ba5394230820f1fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc0648ee3034307fc0768fe2821f003417086d30dbe39347388ee303fe00a41208299084a03b402d88071016212442d9001234211442e0825d211e536c8bf82ed1c2e4cfc6ca40ed8202022c70b40cf801a01cc007808b2586033c18680ed08a201bc72240ed848203240ec90771c2d033e00686d30dbe07140404053a60e153a012c053004a003c17080cf28da494a067c053004a351400780cf1de6092c21386e707fe0b84725827900522ce41e09253088205e4131820a819f014c012800f05c2033c725803504de03b2067c02507fe003c170801f001e00940299253048200a46a28c99025e115c0678521166e097c5b08ef680a7003c012810f00a600d47fc804908b6404c105925302ea05b48e381a0821f014c01a804903ce008c08780ed015b45fc8ab80ac821f012422d8af908261944321938480a7003c170805304f251ac01283ff1de6392c37382a5163503de220810f0a1e13d45a28a73169603dc07c8469094e22c4241405380e60094007808b1c2a0ffc725821107ca09041528ef70dbe2c6c0298b90843f022c9618e1520ee3b82076d253004b003c170800d004a0cd407681cb806a04460f38f7d0396548417790e281db0444076800f05c219dc86a92fd043e05b40758082843f003c1708323261103b6088800f05c20cd4006823901d9044600782e10222404c168860882230454007800d29a2090411284511a7e086477540ed85ae534412084511a7e2d847754025801e04bc98e845b045e022c0c58111030e06b48bf852719e20b5c012946b263a33c4163800d216a30fc220804908b6104c25884fb0a46061c795800f05c209e40a585c10a4e03b40bd82ad20b607743a8874b06fe0f8417e886910920a941004111825e4c740c5821f0462044411cc4272b010446006800f02964c740c5946b011611447728e0f02223912118c45b0cee003418e823b2596177c984421f8116116c117931d001e089410f84511c1e41dc76d842f15f211c49fb4225801a0b841b2421f801e0904a684219854a17ea108c3ff05763512105c2e107fe007a0f6cb37258635120eccd4725863b8a00bc0171f163d04179844083af0b84369801e820b1484082406f8f4e012422d931d001a08348cc81c522fe05b437d844100de076a0e2c7a7263a0e9c7c986730d3e0984a6a41ad8cee4352076c45b1e6208bc0768e36834311040ed416b8a4e05ac1b64181870a05f45bb8813030244820a4c38502fa05220c0c009000e07120a4c2b92226204c418885b028b51140984121a1960c1c0cd411d88ba12cc2fe906c81e3117c02484ad25860b8c79840ef9efa0c1c19d40e982e63f3493f87450b42148422e82531fd2408405e81ad1f85004609d92c703b208ba007c011001e3342008c00f002200341fb40bd84a619e40b985a122c212cc08e4011801e11447498c71161203bc0458e0300723a3400884531d3208348bf8083079901ae22d8049074e0bc425682c10472471c209878b0c0e1a0a008c00f08a23a4c07780110116380c6388e91020216642298e99031645fc0418e591afa04946e2838522663a541d387910b3e2a22008c00f0416003c71880ef08a23a4c2298e9900222c24638820d1d2a3a6c0458e030b2201ac74b8427050203e46be8175017901ae5848c7108b610bc57c84ab04e20692008c0ef08b600a40078e9b08a23a4c5848e91084a03c474a806b0116380c08082811d2e06046e28527045e05b40748f31265e2d341ea8011046103a60b685270f4e155422d822b01d201242b68af90826190c60b40f1801e3a4421280ef1d3611447498c711612022c70181010b320a0474b8261182d03be00784511d26082c077946d1c6103be2298d2b00763a6c07886db1d2e048407740f1961231c42298e9901e203fc695803b1d3603bc74a80291a5600ec0908e97084e091c0a283c11c0605e4a4c81730759048608a8e9881ff115c8078173032d03c62298e991a5600ec748842501e2061c33b806b22fe35f496a880903aa4fba078cd2b00763a6c077c1a11cb1033e07880ee801f023400780ff001e0524655845119c633ac0eb8ce522fe32bc0f680352026455c0a68cb7013e04840678c2083db33ac04b8cbb0306330402b8cc1195e339c675845319d2025c65d86db198e19dc0908cb70a4e05b48ab832702b60dec0099323157504866738ceb08a633a404b8cbb0072337436d814f013e04846108415055a432c86f926a83af003c655845119c633ac04b8cbb007233740a48ce70db62c240cb8ce127ba11042298ce922fe061c6578125198e03ec15c8a8f060e2a020cbc2f1032d0526007814901ff003407f4149801e32ac2288ce3187233ac04b8cbb029233940c1845319d21bf43d38b65182e4c5497085d51982331c0f081d70572444c0b69321049a204a0a4c00f195611446718ceb012e32ec01c8cdd08ae1484077822b19c216642298ce922fe061c66382b90292330401a901318924c548ab87910e8e0ccc2a58cb7070a0b7c5dd4149812e32ec01c8cdd030e331c0f081d702da3f840a441d7996e05f402bc29f225d00de0be8c3c801f003c006803708a607b201bc00f001a1144584808d08a6351477480571de6109c01b8d93004e025c70a80f91fa642740bc888d1ddd00de0ba8097202638547258219006d015e006808d1a8a) (ReplayFast.packedGroup 6 0x3a32037c591001e53640c182b71032205c46488c50d5a1ddc2b1402584860092035c23d02e1014e33e82cf29225204095400f88a6003a010c03503ce006e0568022801f00e400d8cdd003600e476580390036003476680210036014c00786df007231f4035800f00723b2413286df1c7e03245e98e631a72022c13b810d22fe3b1c13a8d8680a7008400d800f0dbe00e463e80531c7e01ae01a806f0116455c0c5810d1b9a4e4473140538dbe00e406481151cc50086085801b803633a4010801b025e014c035806f801e0b84a36406b801e00346758cab198201ac672806f19ce090c05e8025198d02f60078cc100de339c12182e104f219dc8bf90d5195e330400790e701b501be007800d19d630e408a8cc7053244bc0c18225197501ae00782e1020a026a02dc29b16d9008600d802119d100960f0829914dd0086006801b025e003c67586df00a6008466382b100b600d40459157004a32ea02dc00d19d6003c0108cc705621b7c660915b05322dac0ef87ff1ee6179c3d688a710ce30fc20a87a7001e003467586df05f20bec233824307c2161467386fb0fe500860108ce5001a116c98e800f011608bc0d6917f058e32ec293852304e242d46578cb719ce30fc20a84b680a7006ca2b4021801e003467586df011632ec2288ce3030e331c1588021202605b4012d333196d0086228806f19c5006e012800f05c2033c00d802107fe007c00d8025019e008400782e100a63bdc04d8c99025e114405e8ee880a7006c01280cf00423514737800f02822064437881310b60abc1ff82e10d421b7c16c809b08a23ba40b98ab316520e649c14021801e0b84809809b02e6059401084511a7e39a477281af1ba5008600782e1001a302416c845702760e442288e690376374a00dc01b0042082c007402180360124007808b1c2a0084451880900a63bcc1bb824b15fe016c77080f91b26410c92940538042228c45b800f019e006c0298ef702d2022c70a83ff00924c74039812f0ba217f48af82f3043e07b4770849d096608f42cc810109d61d7c33385d90e4e1f0408e4021801e033c00d80531dee05a40458e15009200847798aff08a208e4770402180e6457c0f6802080a7006c0458e15004a39bc00786df0796003c36f86a10036022c70a80cf025e1144774806b166e00869af8ee08037033c012800f025e0034809808b032a006c0108e1700a63bc404080cb82da043a029c00d0116385c98e800f00a63bd457f823080a700340458e172026053403981d9084a03b49af8599038500860978025019e006c00781952026022c006804908b64c7401a813301964d4c01088a711924c9c2f3811b0826050c0e984ab08a203dc13485db0f52014a07bc8a710de4e4c70740218562012422d803508a200840ba816d03b610542338787049603dc2c8819281ef03dc6d940219dce3b9470785910041032e099801b001e0ac40ca804908b600d406588a1114e216c46493270bce4c6c2098f8b03ad032e0459013263a11440d0800f019605b40e28467084a09641cd8e0c838b06ac212858d26be38420d5cedd0b223832065c32501963b6a099c01b001e0ac40ca9013029a022c006804908b64c7401a81c5063a0ddc2f385df264e008c47188eb119202744188871114e11442338585043212b4106919f1dce383c6e9824b026606ac17e421988823f940568af8838b006c00781950092116c98e81c5114e232499385e70826084625993f683af008c0ee829b0509071696185d7001e065422881c508ce109460b8eda838b4b0c2eb808b182e3f9200dc00f032a404c0458dff038a06cc8bf816d003507160a6931d001e075c7368aff038a399a0ebd2c31cce10949af85990202070e454884507ca06f20cac00d05c21b4c0a5907d0f4e0d920b4c3ff00924c74097924103ae3bcc0ca87bb0ba217f499e82f302d2096c08e84b3043903de14d9291295d033e012800f025e033c07b8e6f1c96351495d82af0532090401d92b9166e0c7c181915903860f840eb936f1ded03de00782e1001a302407b8d1f007601dc40a88090422392480d833505ad084607b800f05c2319ca688225013503de00780f705c200346048d471ce200ec62b40f7801e090436f80c904323492067c025001e0fec09782e10092033ca35827904220ffc7378e4b025a3bcc14c81e10dce109c0458a6f16b62ce470a8ef70b8a110483b80f716a2082c2cb82398d7e3ba2108c00f001a052c10882391c5a39247268e47011637ec2c883cb004108e6007800d029651ac11c8ef51ce23bc42138299011609cc70b4239801e00340a5946b019239b4735808b1bfe164417580208423003c006814b28d64c7404582111bf641dc721820d29a10846045800d029651ac98e82111c2e41dc118cee3041a0202108c08b001a052c98e80c9061a071610681b2819f0094007812f019e39bc7258241038a075c0648ef722be3b8483b927a838b003c12080251cde0a641ff807301164b0c0f6821f1c2a3b8436f81011dee016c3dd85fd100e0d7436440cfa63a033c0d0c42f15f212ac9fb410f877a376a067c0cf001a003c08781a11c5a39347218e47084a163423388a710de4e4c0458dfa8343003c067810f001a09041088425038a0684087931d01920c34112c17317fd084673380c91dc507160078241001a)) (q (ReplayFast.packedGroup 6 0x7c2eb8059034600c48098215013201bc085409984520dbc0628081a3ae049c98080e71e4501be00d801f07ce00de0408037023601640078e9701da1b7c8b8843100de3bb2040c0370db60204228811b00b200e40078ec51d2645c4218806f1dc9020600d9013029a046c03480590072068c007803100e645fc8ab805b013202048b88431033201bc15a93331ba9026601c800f1d1a45c477c40819cc64ccc6e64069803601cc00f800d055a3df46044037806e560408d805900e6007c0068081113e3d2c04c80691732302403c817d1b8a07e46df409980b20204034809881031b6c04080e308cd0266039811b003e003460480590102227c7a580770002001c45488451142017404c80bd2236399c0fc8e90817b35f40fc8d7081333b6c74983c71b1902060d185971fc901a600f801b023601640d1800f00e60034061403782360164007801b006200dc74b82b70dbe45fc8ab805b1bae4ccc7364037a2fe1b6c08d8059001e006c0188073003e00348ab805b181202042cc842308ce22a4034884502fa00dc1e38d5e8103399c74893331ba1016e007801b006201cc00f800d02210166228811b003e006c809800f01260434039800d1c06383c15b817502da359c6d992131c22115c0c3813b05b237fc9f9839100b5006e02c801f001a0204089801f001a0164039801b0da6046c7268e9b029602f47788183001e00e4766806100c61e9c7388c09050650e40d780790b82376c4098b992682017442480991b2902f6007801f001a00e47668c9f0d0a04bc22b82111e45016602c811b0036007c006836480b3046c02c801b0dbe1b6c0898e311d2a3a5c0c180630229016600f801b0dbe003c04a859f0f4e30bc0a680db022600e405e8dc5030e052472c401b80b2006c03ec1e9003d016609580c100b2006c08d81130072068c00f800d1d9a3bc4162859100f904ae00d802f823600ba060c1130236006c02c802f0346007c0068ef103fe060c03ec07d0106376a02cc01b0072007c006800f00b245c476640598226046c00d802f003e01cc02c8187003e00347718e4d181216648bf827b1b29016601c801f001a3b32017c01f001a3a6a00dc02f0036046c089800f0382042c8b8843100de071a017c01b0236044c0d18073003e016406082b7005e0f94152919701060132017c00f007245c42ce90431b0e0f94152928d064e056c8cb886902fa22040178dcc818300e4039801f0d0a04bc006800f1d1a31c407f84311d2a060c060811580ae3962060ce950b22003c01c8e8d008a007c01681a300e6003433b8071010645fc0a68dc51afa3be441c82ad093a432c2088b650bbd016600d811b022600e4039801f0d0a04bc006800f18ce38fc71880ff086201bc723401b8036046c08980590382042c2288ee500de536420a8f4b113e4d7c76d40598036534408d81c100b2042c007804508ae0304219840f0bce2dac0d940c188a23b9c0128e6880b3006c085800f008a115c0f8801f0d0a04bc117852927ee044c0d1801f08ae08bc294823b0cee4b2c007802d008a07c4342812f001a04740bd81ef0bbe49ac393841300ce15a42ba8573283a1e8c060401b8236044c095813300b2006c031800f0506111c5b2801e80c7045400f401b801e0114219801f030e115c791840f297e00b400d405980b2018c74b8eed056e0c64a6c406380b204cc0a0806308ce007c0d18073010601340344063882a108c031806f1db901a644f88a91e9621148b980371d210166099814100e6007c006818705b2302400f800f008a115c290822b22fe00b40c3800d0b3e01645eb81db0d2201a45ea8b7503ee2c8a0a0c1a3003e16640d58e911dbe061c0128e66826700e47618e8d0b320adc1f282a504f6465c6c3817d17323732095c11b022600e400f800f1c7e390c718812b26be10540378e47030e115c71692652726179c433887b264d04ae0898599115221148bf83c71ad50186007801f008a10cc0308685025e0c6c24393f6822703dc00f800d1c2e044c07b800f012a1b7c701411381ee516408980f70236384400f800d1c2e380c15b800f005a01c4041917f029a36cc90a8d6682370254007411381ee5164089811b01ee115c00780450866103c2f3801f030e007c006800f1c2e37ec6ff809516d6380a08ec67700e24b2c0bb411b823603dca2c411b822603dc00f8187003e00340078e171bf6384c6ff8095004a380a089c0f70219043e19380aa81ef024c007402f8776036a00fc45307fe003c08782e100723b2c00f8453001e33bc229800f021e024c70a8ee1005e00e47658113023a021c779811b01ee47944218e6f071a3bda08ec8a9108a046e229800f021e024c70a8ee10b3200bc15183c71bb252dc6c9402f88a6043c00782e100723b2c1ff802f1dc2007e8b8801e805f114c0078cef08a6003c08780931c2a166472580391d96044c0228c99025e046c779843323ca3bdc15b806f1dde115c20785e7229e1ab46ec88e5005e40041e38d928237114c087800f0126385401c8ecb02260d9a087c4530766003a07bc02d045209b49c2900727ca450206dc52701b503b601c8ec8804300b48ab917f08ae011429081e70476051c0109031082647b4306828f069a413a01bc00f005a45fc8ab8d7d006e371206dc16d0aa5033e245938c819333ec68f40bd8dbe) (q (ReplayFast.packedGroup 6 0xf8445c88bd1e96202403b9409040d0736007804c82e306cc14b827b020205c40e6859501fa07465cc811a839b05c40dfd17f035905c622a829704f601cc26081ad03ee00d48099157029a0654118811a81fb054c173407b9e8e3eec03d400f812e01cc049801f04d2404c01a91c102ca07440e681bf018e00ec147828304ea01cc350811105b2087c03b881300ba216c0b8858716ea2f0c5418aed072e03f40c2800f165235720b8c171176a0412134c01f012e024c039833504d10a66723915b018109a61348038852f0254030428f834601cc260805885133df4017427b80e6130413d428380e613040d1828284d30654134806e84eb110c144801f00e613040d1805904ea046c0c4c1890a5a0594a464275a0fe204c02e82748513025c01c428384920162140c4551d3109ee22a805884eb2ed40ca424988aa06ca10dc2a704910646006819083eb1b8c0fa40cf8b52033a0f5c1eb21f104d610b90bd043502fe1c4881280f73d2c7a3807b017e04d2134c0fd04d109ce0fb819284e30f9415282f684b705b413182c283ef016412d81f684df4b8c1e7831084db053c1184269805200ec12090ce846304048a68231103907de134917f01a6068c09281f700dd098e19b87470e9a4d020fbc16d032a098c0ad924721ce297452d81f714d109a68bf826884d7046c031802e84d3034c0ca806103b6046c40e814f0463135c17340d381a608c40a5426381f60b0a130c16d034603ec0ad8a5f16de4d24a0d425d834605f456a8c2b16dd096e04a802d04b300e4038816d02ea046c0ca80fb04b1060e0c1810484b30f940be815104b500860108257202605b40ba81db832a046c8a68060804300dc0c9809500720f9436e82b70d420964809814d02da05d40ed80fb022a4ccc92881870b1e00840b841db82ea05b40a6804507ca0adc04a80350d42096c0c1817d020a008422b82d90226076c14d8bf514e9096e5ca917284b3107400d42579be630320c0c17d01d9018e0a8818080b306b4026805900c6095c0b9818d16122ffa12bc093166e068400f8173012e00e4126cba30477404c03742399eb6088a031d17f00c6068211bc2ad067a087a031c01f02e6025c01c901300c5037608a8b49030d018e5e9806900c60262007c00f01b908c600782b28453003c1844227801e09aa112c00f1f11087e0078706843b003ca324219801e2c7210ac00f178108460078c3a841b003c627420b801e3792104c00f1c4507fe0078c5a83f3003c62f41ed801e36820f4c00f18c1078e00786ec83bf003c78c41d9801e3c420ebc00f1d61074e0078ea6838f003c63a41c5801e3c2a0e1c00f1c3d07060078f0c8377003c67a41b3801e3b5a0d6c00f1da106ae0078ed28343003c69d4195801e36220c9c00f1d9d06360078c80830f003c6ba4171801e367a0b4c00f1b45052e0078cb08293003c6b44147801e36020a1c00f1b3505060078ed8826f003c7894133801e33e2097c00f1bd504ae0078e1a824f003c651411b801e373a08ac00f1ac1044e0078dc0821b003c6f6410b801e36f2082c00f1bd103de0078cb881db003c6ee40e3801e372206fc00f1e2d036e0078e208197003c73d40c9801e3322062c00f1cb903060078e7e817b003c70040b3801e3a0a056c00f1b2d02660078e52810f003c65e4081801e33ca03ec00f19a501be0078e4080db003c6fe4069801e35b2031c03b05aa41fa02cc00f1da201348bf800f0126025c02c8ead1b4235447878cf720fe00ec40a8809181a41c202cc1732026003c69d800f0126370c02c4061801e337a02cc00f0126025c1358059003e01845b08bd3004e35b2030c00f1b023a9c08280fd004e3aac7e980b302f2037415682370e0d0166007809304d609e4220800f0d421c0c59c86d50dba3aba026c00f1c1500e60078e8e806f003c76a402f801e399200fc00f0126337a00dcec1001f00e401b802f0036007c006800f05ea3b3201bc00f00da00dc0268061005d013600780890036078a01bc00f0112006c037843d005e006c0078d3d0126345c2cc86df00a20f940318d2527264e444368d1120022e6499f83d6805f00bc00d801f001a003c0448d46805f003c0448069001e022401b80590dbe03dc00d8d171a8600bc6929391004a34440b68226805f003c00d80391a7245c400f82e10cee43548bf8083005e03240cc804d1a3e439c1528ad680df006c00780951a5500de01b800f00db0224034c01b0879016e14a8137004500de02c801b00b601a4809803702ea350c69e82971a1501a602d800f0112016401c86df05c2006c6a18d1f1a7a34e4121814101bd016e00780930036022468b40598236006c69580378112003a00dc01b22fe00dc03e402f801e0114218801f006200348ab81db088a111c86a85db0ba639843069269015a082403684f32395006e02c801f0036404c017803905c201a401b800d001e3b348b88ef100fa032c02d8e7080d300dc007801b0062007c0068093007201a42eb826d20260854037917f018a08a40c6406f806e006c00f800d1d9a003c136801f0bae0854018822906de0202034c02f00b2007c1708037001a3b8c77a8069010e166444f88a91e96211403c817d1bb62e641e38d9480b3007c0068037001e024c70b402f805e00de00f800f003600dc13685d728c2003c00d803704da) (ReplayFast.packedGroup 6 0x3b220cec039286a013442d916b103223240ce803f202600b415c8073002a09fc16c829b16920f947aa831f16de077411e8213042e03cc3a59195025e07ec7ca41cd807204a48b88117039a204c7af801a839b216c0aed15b00dd04a6030813f073d019600a8141012a018415c827f027e00ec03b8813106201945cc804d023608740944065827e01340ca82b9007601dc40a88091026216c0c6809502ba442c07c802700aa08f40e680b908f2513403240b990b6017404780b90212002c1ce828a839b00eca3b811a80cb1054584822300de01941328457093604ec0e641898b821e5c5db413f8886065404b8039003e04fc0138813106209240c4811b013e07c497741f5807200d4809811102ca08a4017821d23cd07c61c081f100de4bb410e41f190b600ec08b915b005e19dc8d78294839b48bc81c41918002005409b418584862bea0c1c269025d06060c080a682f703dc8b88104827f045c83f8038822f00540a040d3812604ca01ec03d034101261c281b114c500f604681ad0326022c124803901120134024803d02be034c1f28595037a20f40308195028200bc114802708fa045a01ec15f01a604942ca813f01a60f940af8595037a20fc404803d02cf06340c5403d807a018209fd1f508b64c7411781670a5a16c45338a7d214204fc3d18a8907422a720b3c177220605ea083c1ab005e4ce408d404981120504026806107ca041c080883d108620fc424885b10de20240e6804903062e64114867702cd060e0808107107e202441e885b030600bca51801a830719dc5cc8167890200f6037801b048200f41034049a63a0124152806f031608a2024c04902ce00dc017915b1eaa01bc0ee90130bae093a0b3d31d08b619dc0c58b99045e05ec0ee806f02b300a4120820121560bfa08bc2b10213017442d916e81f705640f240e98192452c08940e1801a06ca06cc1bb01ee06149744015801a005206bc3e50f3203ea00ac015036602ee8bf80cc80634bd49634015801a06cc00a80e901ad00560008193002a035c01d804d019a2c240c6845d0a421674018825f023602ec01740d7832a003c0708037022e005401d805102ce00e4052824b01b200bc08481ad01b200bc15481f501ae0c0a084c039006e2c240c68173202601bc13c812d05ca08cc08486b7221d059e04b8117802a0384013803b0356013401b80f9258a0dac4098815035a20c4404913700aa046c123934f00dd03860ca80e1012e0642070c015007606ac02692c506d6204c0d68831226e046c0c8816d022e404c017816700dd005600a8060806305c460e867b0cf23eaa00ac015012a024c026801b036600b401880cc81af2fbc0374031807200fc0ca8b09031a06cc0008193016200dc37180d7005e19f4018825300de09640d5912519fd035e01f83e501c102c61da819080970f943cc83b88083027c0a78604806319f47fb904722ae02c485140158062018422c800123ca064c0d98195006e01bc218917101ae170c0168093005606ac24e804d012a00e400a81ad160a43f4004884705d100568ab811b00820052022c1831f5d01060ad804080630a5c030824908b201140f883fb043200c4049800f01ae12c4025821b009a06cc01781ad00720a748ab826a843719f41668221277d003e0c9800180020504006800f036506c63c881b10455003e10d800f01d32c2407480cc814b1b4c052421b843609b40c8421b819a130410d805104ae1104007817304da404c113426d812e003a113c12d04f2089c59a8261806e09662e1806e846306ac24f801a8437007c007407d812601f2007c00f009905c6293822a801f05c4006800e83a305f45ca914a801f00040078140839b10a483040fb8dc6086a007c30f22fe003a06cc29d24dd019e237846d29665004128400f832a06cc03380fb001e06b42ca815d08fa0732033c067001e0b841c9406780ce06ca031c29b00c5019e0338415001e0744290845d04a6097c06c83d10a42117412f801b005e087491940d9a3ca499401b802f0d621b04920829d055e2de2033c06723ca08c406c801a846347941184067801e0744129852108ba097c01b802f24820a7415783e5209221a442d8f29043a056c07d84c102da09843598b9d00ce29aa118c1ab2246006a0e8c02d01f606ac2c7915728ce046a070c29d01c107361f28799299d003e007803882e300040a0400f861e45fc04a830f098204940ca800f00c20654136811a801f1304069816d2026096c0374001801e000402640fd87ca097203cc21f00f100060e680fd00c200b40008259035900060e8819501fa00e42ca83c7107a20ec02e8f4b1eba00040b841d1837e08c41f282b70b2a057c92881d080870a44984949700860b220c0cf5f030245ca0c1c17d030508c607e803883ef115470a41cd80a203f4039800f013505c6003911a81fb0a5c0e6810102e245fc5cc81ad0b2a03f408d417182e207dc01a8297039a0404028800f00e61a842608125008e008412b844104621254545826788fa0652023c2670dfa175c624931507de40e486680471f1e5052118c4c100e600840d641f782e20a5c0e6810100a2003c26081f70a6a165407e806f02362e640928495032a11f453d86ff04620a7c3cb92e1005d07de03984c103ee06b2134d44701d908c62ca8101007611f40ae94cf0a7e)))) (q (q (ReplayFast.packedGroup 6 0x70c40c91712166060202fc04f006a455c08d803522fe005403980950222017c0a38063030d017e01a917f002a01cc04a811122ae404c0a6809f005e00760be8073002a0b641c28131106a205c02f81d707ca0abc00e405f80e601e2027c03522ae45fc8098173029a01cc04d8087029603dc04f817d01de005409980f70192089415c948480631c7c33f9308803b0a6c12e4019848209c2001c04f012e000c026801d00320254027401d800200c40c94019832a01841b581aa80070924019804f00021a1404a807117320534001805f007601b403480cb022600640be80c1023e07242c581b9072e0072036c001025636cc05e8019070a01140e440698076045c15c8077102620c4a09811a80bf045c0008087010203dc064822502fa006415c80d9000e072200ec11b0d0a045c000801d025602f400c82b90272070a00ec03b02fa07241c2802e8007013c5cc812103ce01bc0278033012a2e64038814d0cee07ac090801d03ba079c0f7805f0d0a0004034806d010203dc056801902fa047c03d84890376211c2c581b70dfe232c07a92e10b8203548ee83211c6e08141568003184101b608d802900761a14170800100e605f403d81c92262211c1c083130706028471b8307060a4b1c2e08201040a0914123823f072a2b645c8819903c6006447681270ff501a60278033012a2e64038814d0cee07ac090801d03ba079c0f7805f0d0a00040348019032501a602280691e9601ec7d180f680d30054000883b108e01a408281c1037600ec01486ff119607242e08381073a0e5c1018e370372091c15f83050b0a4fc406f40699076162c0dc839700c200ec0f2811a80bf1a140578b09000201cc09581f903fe07a40438db300da006401d8029038601140cc807503ca2d0c5c6881307020e0c42380a11c6e0c1c15f8305258e4b8445a85c10e861e74393848901aa41341908245047e081443a8397104e040c536404f80be2e64027405f8072000402f806908aa026405f80190416032c031812a817f017c0348455013201cc00a82d9022e00e415b80c1008a066414d8ad4813300e402781170002024c04c80190416032c04080bf20fd026604980732412031c83f8f43053101a622a811700720adc02780150a6a00040398069003207641059189066a05bc061812b01320f940be82a504ba465c0e786d315b20ca40cd406980be045c01c82b7009e005429a807303be04148c4833502de030c0228199038601a41f282a515b209bc12e40b9856e41fc8b990f701ee024c1b4405f8072045c027817f00e601340498334809f00e4027800f009a017c342811702fe00640d54069822e0004036809902fe0064723405f809e0a0408b800108aa07dc0ec817f0032077a027c4550366013c01d801e809f045c01c82b7002a01cc02f80690172072c02740b9807201a433b805f042a024c05c811b054a045c7ae881910de204c42482b72426308407d814b0016000c12081fd072a056205cc13f035501a602f8039022e3d7440982b700d202e402740698072045c7ae881310b6005403981f4809f013c085405f8072045c7ae881310b6059480980690172017c71640b990b6045c111802e80d305948098039002a01cc33b80710026432ca4b82dd06820cbc0ca8161179e01ba02fc15d022d013e034813f02ae391a021d151006d00fe42c82868063115400c402d81f2451c96b4023804e03e405c4019836604fc0168117004600bc33b803f00a200ec00c852d17324b2c117839f006207bc86582ad00ee205440488930086099406894352216400c0f640438b9e502a018c13f009a00c400c867725961bfc97092c70e8600540f58613173247d416b81950ee21e740af803b01f206340378727064e513423c808f1046202ca0c8055082a08f487d40318dfe4b8497992c6803300ec028813f0cee005429a8073182a013c0bb9399066a07ac090801d003207bc8b1803105260e04021869b0dfa017c0e4817d01a301b4053944701b5017e0c1810a808719dc0398051066a07ac01991f5230e1e248ee83510e4e123c3a1873b01aa4b1c07a830b0dfa099421d822d01b63fb4097403180e6014429a813f009e05dc19a812127320c14183828d258e4b843a191f50062168c90f93f6807f04fc011802f0cee005429a8073007e013c0bb9399006602b404a805f2196010c8839497239a1c4c38f82dd176e178411a936680bf04fc29a8073009e05dc9cc80ad002a07bc08c8095273247d42d1805f075e50740688bb6815b14d4039804f02ee47d41088335024207bc37f88cb25c21d0ca06404f80e24b64009804e807f04fc08b8023005e19dc00a92cb015a021c03680a7012a00fc70182a500be061406d40ad805e19dc9658b99022e008c00a8129029601a40568095028e0adc15283e5241e1b7402f81ec8253008c030806f012a045c0178129054a00e2094c09502be04a41f280388253025401c83270cee4b2ca1a811d856e483c7af86d310261a6c44083ba80cb05ec0764023827e005429a807300462e6401781e700ca013e090809a804704fc00a853500e600bc8098177006a19dc7bd92ed03ce0194088811d057a0c0409e90e300460d0c0274065812a030a016c13f002a019408b82b9025245c401681cd0072067440988691ebe029c14d83e527260bdc36e823d01e6) (ReplayFast.packedGroup 6 0x5049fb8042808300fc01c403380820072007c01d004a063c296948d004a00cc007816d019900ce019801d007e00e4020d18d004900fe046801c8067007400a801f024a007401984ad0f5e222c8cf8024806700dc030824b05c20654013801d0036099421d93db02820384029802f053a2a6458a400f8066007422f81b3003e04ec070814105c20634584802502da14b48c68001045e08ac82b800f289a4b0c01782290ce6039c27e837d1f620ac45b78fad1e6a19aa019c3e5009900c6026801f00c2065407c81ad032604941338a7a804b00c4026811b004a007c030801d07ca0064019803f03660924a7182a9035a05d4290819501f2010403791c7024a29fca288a7880830f94120901d05fe21bc412403f803a09dc0bb80af0025006602683e502360b84017821d045201040a0939116920ac436994e50dba3dcc01f81b3006e219c3cb801920fa01ba020c04d07ca038406680e1005e046c0268175032a03e401ed1ab254220f40da4031809a046c012801f002200c201dc1b1157900ce070804d003a13241678ff9035a3ae403780d7006d00c602683e5003e0184809806f04820a9417f886900ba40748c48194802301341f2811b05c2007422f8061031a2c2436980310282539436e81b3006e404c008806f036200bc10e8241157a2f7455040318da601341f2811b05c2007422f818d1612003407087bb2482234401b802f033e2af401480b1019900a6017811b009a01840c98f3902020122012c14f02a606fc0ca402181c205040d982ad05620a22000c0010079007e044801d80020682009c013002b023401c401380020654030800d007a059c0378241009a0b840148b09031a19dc5cc83e5182a046c152801310d20bfc00c86d3055a1a6c149918729ce52f458940138cee2124440801321960a4c0ee8381040206241dc4013909220c416380330cee0b2c03f8085116a016c0ee81ef040207f42e08321176e2f1c12a9064801f168c8cf400380c206ac0ca882f0235000600181ad003a007c00e8117002a004c007800100c201348b880e5003500760098001022e1b6415b907f103221bc824804d0026045c0008ba302e608ea009c013002b00740d54013804200941fd805f001e410c0098015006a025404b915704ca076c026401580de004c018805f0a42003c0679043066e000400a921a806309840004015864e00041558685025a2e1a009c095012e01840268701001e017c82180010026486c02f803522ae00c408d4013801e1dc402f90430002004c0ca80312431004e007805f2086000490d805f001e167460e816d208600941fd801501f201bc12d85092692004a018c155013e03e48a581d11026017441892d7072a0102012c0210036017c007801500e62c2404b81968043058c000401d803a02ec000401d800606b4010801d0002005408b804d29ca06a401c4021852e065400e8001009a4b144098831226e046c0b6901300de098c16d401d8002007400f9219034e065200ec015012e00e40a081650002093400f401382463eb41a09062800300840d9805f002a07cc0008073009e011c00e867700e24b64009809b0522525c16e83550062009409b40318cee01c4009829100e60054a4b82dd06aa4b6404d800304e6009607585ab0cee01c400991f5006247348e7401d803a013c00a802503ae034c059917f054a00ec014824103c205a419381fd256e211a012c01d008e013c0398237004a01f4062803b0471009600e917f0126011c001807303e609cc2d587a7016e46649728479008a204c012404580ba216c8ad80dd022600ac0874025a0fe02e40dd401d803a011c02780150002082462e81e90256380c05e802501b6069467893ae803b013c0d18083009e068c023801500020074034810d04162bc40718057004a01141c5812e803b05f40d18015000201cc0a8806900da007402b809d026e446404d404780b205b40ba8173029a013c00a800100c601a4036810d041604540718057008e0dcc1b4805100c901b6034801502fa007402b809f02d101a6039801505b202cc10f80c502260a9407e406380b205b40ba804f002a19dc0318169028e045415b82a507ca05f40ea919680c707cc0ba806323ea19dc02c816d02e605340278015000201cc193806d021a082c10680e3054a0f94034811d008a03fc076406d864e00ac0f9817500c619dc02c816d02e6013c039817d00d201d456b806d15ea0eac3d38af680eb071c00081d323ea005403981cf0332432c07f81dd11be3a32036cc2b0f4e1a6c34e8af711120e848f08af280d30a941f28ad718562e02031d0e728762eda02cc16d02ea05cc0a6804f002a0004039820918ba05240f4812b1c0636cc0158327056e027c61081c30a4203fc0538f5f1026017405584792395013e00a8141000601cc0f9804f04e5011e02c881300ba216c111804680b303a415c82231ec2217c07b8225106a0102027cb090751011e064901d0225008603781b3002a000c0008073006a404c0a6804f0322071402c802122fe455c02381430416182404f801d0195013e027805f800606b2027d013029a00d4039817322ae013c028809b01de046c00a8141009a05f48a588131062216c017838505720512027c03522ae45fc8098173002a01cc02780950222017c1048e03017a36cc5a481af0ffe)) (q (ReplayFast.packedGroup 4 0x167c04884b90326005c1188a64801b05440ad811b02d60652004c00700de3fe400e40078082001c0ca81bf000e007429a8009049202240094009854a002408d804d02be00bc10e80a303c206ac00681b306c6012a006c02f0236013400e800d028202249c8806100320042004c00717320652003c04d0016007423c800701120182003c32702b600ac152824101f2001c04781fd1046002440580548017013400f8061001e006c0ca802701f200fc01c8025005a01bc1208327000e07f4004800b00aa207ca14400781f221344278823101a50a40038206805b009400f806101f206ac01c83e5205e046c0ad8027006a00c401780330d0a00848ab81ad0b1606f441e883f00ba216c40482850012002c0ee802c8067007c01c806101f206ac1f2902f023600c4012815b0366029422a81ad183a4d042c2879704fa06f404e883d1086237402e886f0d1e4b5c17f85c1064201aa018c035031a00740c59157061d009601c818d003a0aa411482a50366062c037401b81760134007803f173200e4057801f003a03840d98141020e45fc009400f808200cc01f8039001e009400e845f0a5a00e41548229045e06ca007c03f032a01340ad801f00c203e400e845f031a2c2401c800f004a29740c7852d02da08ac0d6803101e231bc124944d0036) (q (ReplayFast.packedGroup 3 0x94342818b004200bc00286dd006e03cc9fb823d09120bdc0ca802310d10016170802527264e44434811b10b62e647aa8195000a03e40844003809a001c037801d011a00e41f28035001611e4584917f00e2455c0448195029a15242a1811b0006018407c80272582117c1d38019104240c434081e7107e04d40da80b502f23f72004c01f001206b422a80e08013002400e802f011a013401c83e508c2002c23c800d001e046c0088195091a05d4014803a8023046c03080e1015e03e401e8002801f013400e846100120034584818d00c2002c9a5816d0a4e05ac0b88067041e09440ca867b0cf2458405480f91f56) (ReplayFast.packedGroup 1 0x74045801d002a001c037800900060004026800b08f206b400f806102be00d40a0818d1612007417083e50492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35190 : (runProg 6 (evenMask 217) (s35190,get4 s35190 0) p35190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h86 h94 h98 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s35190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z4552,Z906,Z906⟩,⟨(R (R Z1788 u33 33) u39 39),Z5762,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2630,(R Z7415 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z334 72),Z3599,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1044,Z4969,Z1044,Z1044⟩,⟨Z2140,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2140,Z2140⟩,⟨(R u101 Z2746 101),(R Z7609 u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z583,Z3862,Z583,Z583⟩,⟨(R u72 Z1233 72),Z5270,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2260,Z6875,Z2260,Z2260⟩,⟨(R u128 Z2903 128),Z7782,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z728,Z4272,Z728,Z728⟩,⟨Z1447,(R Z5432 u86 86),Z1447,Z1447⟩,⟨Z2433,(R Z7230 u104 104),Z2433,Z2433⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4616,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1828,Z5820,Z1828,Z1828⟩,⟨Z2653,(R Z7464 u104 104),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z417 1),Z3690,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1102,Z5076,Z1102,Z1102⟩,⟨Z2181,(R Z6570 u104 104),Z2181,Z2181⟩,⟨Z2806,Z7654,Z2806,Z2806⟩⟩,⟨⟨Z611,(R Z4064 u86 86),Z611,Z611⟩,⟨Z1307,Z5330,Z1307,Z1307⟩,⟨(R u101 Z2304 101),Z7086,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),Z7823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z776,(R Z4336 u86 86),Z776,Z776⟩,⟨(R u30 Z1509 30),(R Z5472 u86 86),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2465,(R Z7268 u104 104),Z2465,Z2465⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z4680,Z1001,Z1001⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6138 u104 104),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2675,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z488,Z3752,Z488,Z488⟩,⟨Z1178,Z5144,Z1178,Z1178⟩,⟨Z2223,(R (R Z6796 u34 34) u98 98),Z2223,Z2223⟩,⟨Z2845,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z660,Z4136,Z660,Z660⟩,⟨(R u91 Z1380 91),Z5382,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,(R (R Z7132 u34 34) u98 98),Z2361,Z2361⟩,(R u121 Z2976 121)⟩,⟨⟨Z806,Z4404,Z806,Z806⟩,⟨(R u27 Z1558 27),Z5532,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,(R Z7324 u104 104),Z2541,Z2541⟩,Z3251⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3524,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1025,Z4908,Z1025,Z1025⟩,⟨(R u101 Z2000 101),(R Z6320 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2692,Z7575,Z2692,Z2692⟩⟩,⟨⟨(R u27 Z531 27),Z3818,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,(R Z5216 u86 86),Z1201,Z1201⟩,⟨Z2239,(R (R Z6841 u34 34) u98 98),Z2239,Z2239⟩,⟨Z2871,(R (R Z7751 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u30 Z690 30),Z4204,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1399 27),Z5407,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R Z7180 u104 104),Z2401,Z2401⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z836 1),Z4476,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1606,Z5584,Z1606,Z1606⟩,⟨(R Z2591 u98 98),Z7365,(R Z2591 u98 98),(R Z2591 u98 98)⟩,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z4568,Z913,Z913⟩,⟨Z1811,Z5774,Z1811,Z1811⟩,⟨Z2639,(R (R Z7444 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3616,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4995,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2147,(R (R Z6546 u34 34) u98 98),Z2147,Z2147⟩,⟨Z2766,Z7620,Z2766,Z2766⟩⟩,⟨⟨Z592,Z3868,Z592,Z592⟩,⟨(R u72 Z1244 72),Z5300,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2264,Z7038,Z2264,Z2264⟩,⟨(R u57 Z2923 57),Z7787,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z754,Z4288,Z754,Z754⟩,⟨Z1493,(R Z5439 u86 86),Z1493,Z1493⟩,⟨Z2437,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2437,Z2437⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z964 91),Z4632,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1838,Z5854,Z1838,Z1838⟩,⟨Z2657,Z7474,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z443 65),Z3696,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1110 30),(R Z5092 u86 86),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2197,(R Z6618 u104 104),Z2197,Z2197⟩,⟨Z2824,(R Z7661 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z615,Z4084,Z615,Z615⟩,⟨Z1331,Z5357,Z1331,Z1331⟩,⟨(R u101 Z2313 101),Z7101,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z2946⟩,⟨⟨Z784,(R Z4352 u86 86),Z784,Z784⟩,⟨(R u30 Z1514 30),(R Z5484 u86 86),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u128 Z2473 128),Z7281,(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1007,Z4700,Z1007,Z1007⟩,⟨(R u101 Z1898 101),Z6210,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2679,(R (R Z7527 u34 34) u98 98),Z2679,Z2679⟩⟩,⟨⟨Z499,Z3756,Z499,Z499⟩,⟨Z1187,Z5181,Z1187,Z1187⟩,⟨Z2227,(R Z6810 u104 104),Z2227,Z2227⟩,⟨Z2854,(R (R Z7737 u34 34) u98 98),Z2854,Z2854⟩⟩,⟨⟨(R Z669 u69 69),Z4152,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1384 91),Z5390,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,(R Z7137 u104 104),Z2368,Z2368⟩,(R u121 Z2980 121)⟩,⟨⟨(R u72 Z811 72),Z4420,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1571 27),Z5544,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2564 u34 34),(R Z7335 u104 104),(R Z2564 u34 34),(R Z2564 u34 34)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3546,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1029,Z4915,Z1029,Z1029⟩,⟨(R u57 Z2067 57),(R Z6372 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2696,(R (R Z7591 u34 34) u98 98),Z2696,Z2696⟩⟩,⟨⟨(R u91 Z550 91),Z3824,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1206,Z5223,Z1206,Z1206⟩,⟨Z2243,(R (R Z6845 u34 34) u98 98),Z2243,Z2243⟩,⟨(R Z2881 u64 64),(R (R Z7756 u34 34) u98 98),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u70 Z702 70),Z4220,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u27 Z1404 27),Z5415,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R Z7194 u104 104),Z2409,Z2409⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z866 65),Z4496,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1641 128),Z5666,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2595,(R Z7372 u104 104),Z2595,Z2595⟩,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z4584,Z929,Z929⟩,⟨Z1815,Z5778,Z1815,Z1815⟩,⟨Z2645,(R (R Z7448 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u72 Z385 72),Z3644,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1091 u69 69) u86 86),Z5021,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z2162,(R (R Z6553 u34 34) u98 98),Z2162,Z2162⟩,⟨Z2780,(R (R Z7645 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨Z600,Z3880,Z600,Z600⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5315 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2268,(R (R Z7058 u34 34) u98 98),Z2268,Z2268⟩,⟨(R u121 Z2930 121),(R Z7800 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z766,Z4304,Z766,Z766⟩,⟨(R Z1498 u94 94),(R Z5460 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2444,(R (R Z7253 u34 34) u98 98),Z2444,Z2444⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1853,Z5863,Z1853,Z1853⟩,⟨Z2661,(R (R Z7502 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨Z462,Z3718,Z462,Z462⟩,⟨Z1152,Z5103,Z1152,Z1152⟩,⟨Z2205,(R Z6756 u104 104),Z2205,Z2205⟩,⟨Z2833,(R Z7665 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R Z639 u5 5),Z4100,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1355 u94 94),Z5374,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2322 101),Z7112,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z793,(R Z4368 u86 86),Z793,Z793⟩,⟨(R u30 Z1519 30),(R Z5493 u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2483 u104 104),Z7290,(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨Z1012,Z4716,Z1012,Z1012⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6284,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2683,Z7534,Z2683,Z2683⟩⟩,⟨⟨Z507,Z3763,Z507,Z507⟩,⟨Z1193,Z5202,Z1193,Z1193⟩,⟨Z2231,(R (R Z6819 u34 34) u98 98),Z2231,Z2231⟩,⟨Z2858,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u30 Z674 30),Z4172,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1389 91),Z5399,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2377 u102 102),(R Z7148 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u72 Z817 72),Z4440,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1585 91),Z5549,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2571,(R (R Z7355 u34 34) u98 98),Z2571,Z2571⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),Z3551,(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102)⟩,⟨Z1034,Z4942,Z1034,Z1034⟩,⟨(R u121 Z2102 121),(R (R Z6456 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2729 101),(R (R Z7595 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1214,Z5233,Z1214,Z1214⟩,⟨Z2252,Z6852,Z2252,Z2252⟩,⟨(R u128 Z2887 128),(R (R Z7761 u34 34) u98 98),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z710,Z4236,Z710,Z710⟩,⟨(R u91 Z1424 91),(R Z5421 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R (R Z7217 u34 34) u98 98),Z2418,Z2418⟩,(R u128 Z3095 128)⟩,⟨⟨Z878,Z4520,Z878,Z878⟩,⟨(R u128 Z1652 128),Z5695,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2604,Z7380,Z2604,Z2604⟩,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4600,Z933,Z933⟩,⟨Z1824,Z5786,Z1824,Z1824⟩,⟨Z2649,(R Z7453 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u72 Z396 72),Z3656,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1096,Z5033,Z1096,Z1096⟩,⟨(R Z2168 u98 98),(R (R Z6560 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7649 u34 34) u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z606,Z3884,Z606,Z606⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5321 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2272,(R Z7074 u104 104),Z2272,Z2272⟩,⟨(R u121 Z2934 121),(R Z7809 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z772,(R Z4320 u86 86),Z772,Z772⟩,⟨(R u30 Z1503 30),(R Z5467 u86 86),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2453,Z7260,Z2453,Z2453⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨Z88,Z3449,Z88,Z88⟩,⟨(R u91 Z982 91),Z4664,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5992 u34 34) u98 98),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2665,Z7507,Z2665,Z2665⟩⟩,⟨⟨Z481,Z3742,Z481,Z481⟩,⟨Z1164,Z5122,Z1164,Z1164⟩,⟨Z2219,(R Z6771 u104 104),Z2219,Z2219⟩,⟨Z2839,Z7679,Z2839,Z2839⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4116,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1372 27),Z5378,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2342,(R (R Z7128 u34 34) u98 98),Z2342,Z2342⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z801 u8 8),Z4388,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1524 30),Z5522,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u121 Z2525 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3517,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1016,Z4732,Z1016,Z1016⟩,⟨(R u101 Z1996 101),(R (R Z6312 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2688,(R (R Z7568 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z511,Z3784,Z511,Z511⟩,⟨Z1197,(R Z5211 u86 86),Z1197,Z1197⟩,⟨Z2235,Z6826,Z2235,Z2235⟩,⟨Z2863,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u30 Z681 30),Z4188,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1393 91),Z5403,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z7161,Z2382,Z2382⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u72 Z823 72),Z4460,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1592 91),Z5569,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2582,(R (R Z7359 u34 34) u98 98),Z2582,Z2582⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3575,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1038,(R Z4955 u86 86),Z1038,Z1038⟩,⟨Z2117,(R (R Z6533 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u101 Z2738 101),Z7601,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z576,Z3858,Z576,Z576⟩,⟨(R Z1224 u8 8),Z5248,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2256,(R Z6861 u104 104),Z2256,Z2256⟩,⟨(R u128 Z2894 128),(R Z7769 u104 104),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z724,(R Z4256 u86 86),Z724,Z724⟩,⟨(R u91 Z1428 91),(R Z5427 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,Z7223,Z2429,Z2429⟩,Z3102⟩,⟨⟨Z898,Z4536,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5713,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2621,Z7393,Z2621,Z2621⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z4556,Z907,Z907⟩,⟨(R (R Z1791 u33 33) u39 39),Z5765,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2632,(R (R Z7424 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z335 72),Z3602,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1063 u5 5),Z4972,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R Z2141 u34 34),(R (R Z6542 u34 34) u98 98),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2748,(R Z7610 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z588,Z3863,Z588,Z588⟩,⟨Z1234,Z5271,Z1234,Z1234⟩,⟨Z2261,Z6878,Z2261,Z2261⟩,⟨(R Z2908 u104 104),Z7783,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z733,Z4276,Z733,Z733⟩,⟨(R u30 Z1450 30),(R Z5433 u86 86),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2434,Z7231,Z2434,Z2434⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z945 27),Z4620,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1835,Z5840,Z1835,Z1835⟩,⟨Z2654,(R Z7466 u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z434 65),Z3691,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1104 30),Z5078,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2188,(R Z6603 u104 104),Z2188,Z2188⟩,⟨Z2811,Z7655,Z2811,Z2811⟩⟩,⟨⟨Z612,Z4068,Z612,Z612⟩,⟨(R u30 Z1318 30),Z5333,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u101 Z2307 101),(R Z7087 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2941 121),Z7833,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z777,(R Z4340 u86 86),Z777,Z777⟩,⟨(R u30 Z1511 30),(R Z5474 u86 86),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u128 Z2467 128),(R Z7270 u104 104),(R u128 Z2467 128),(R u128 Z2467 128)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3473,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z4684,Z1002,Z1002⟩,⟨(R u101 Z1894 101),(R Z6140 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2676,(R (R Z7524 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z491,Z3753,Z491,Z491⟩,⟨Z1183,Z5150,Z1183,Z1183⟩,⟨Z2224,Z6800,Z2224,Z2224⟩,⟨Z2849,(R (R Z7734 u34 34) u98 98),Z2849,Z2849⟩⟩,⟨⟨(R Z665 u69 69),Z4140,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5383,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,(R (R Z7133 u34 34) u98 98),Z2362,Z2362⟩,(R u121 Z2977 121)⟩,⟨⟨(R u72 Z808 72),Z4408,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1560 27),Z5535,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,Z7327,Z2554,Z2554⟩,Z3263⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3525,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1026,Z4909,Z1026,Z1026⟩,⟨(R Z2009 u104 104),Z6326,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2693,(R (R Z7588 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z541 91),Z3820,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,(R Z5218 u86 86),Z1202,Z1202⟩,⟨Z2240,(R (R Z6842 u34 34) u98 98),Z2240,Z2240⟩,⟨Z2872,(R (R Z7752 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z698,Z4208,Z698,Z698⟩,⟨(R u27 Z1400 27),Z5408,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7185,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z840 1),Z4484,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1614,Z5594,Z1614,Z1614⟩,⟨(R Z2592 u98 98),Z7366,(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,Z4572,Z918,Z918⟩,⟨Z1812,Z5775,Z1812,Z1812⟩,⟨Z2641,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2641,Z2641⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),Z3617,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5012,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2155,(R (R Z6548 u34 34) u98 98),Z2155,Z2155⟩,⟨Z2768,Z7623,Z2768,Z2768⟩⟩,⟨⟨Z593,Z3874,Z593,Z593⟩,⟨(R u72 Z1246 72),Z5310,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2265,(R (R Z7043 u34 34) u98 98),Z2265,Z2265⟩,⟨(R u57 Z2925 57),(R Z7797 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨(R Z1494 u94 94),(R Z5444 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2439,(R (R Z7250 u34 34) u98 98),Z2439,Z2439⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z4636,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1842 u34 34),Z5857,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2658,Z7475,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z450 65),Z3707,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1113 30),(R Z5096 u86 86),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2198,(R (R Z6738 u34 34) u98 98),Z2198,Z2198⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z7662 u104 104),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z616,Z4088,Z616,Z616⟩,⟨Z1347,Z5360,Z1347,Z1347⟩,⟨(R u101 Z2316 101),(R (R Z7108 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z787,(R Z4356 u86 86),Z787,Z787⟩,⟨(R u30 Z1515 30),(R Z5487 u86 86),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2474,Z7284,Z2474,Z2474⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1008,Z4704,Z1008,Z1008⟩,⟨(R u101 Z1899 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2680,(R (R Z7528 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,⟨Z1188,(R Z5193 u86 86),Z1188,Z1188⟩,⟨Z2228,Z6812,Z2228,Z2228⟩,⟨Z2855,(R (R Z7738 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R Z670 u69 69),Z4156,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z5393,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,Z7138,Z2371,Z2371⟩,(R u121 Z2981 121)⟩,⟨⟨(R u72 Z812 72),Z4424,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1572 27),Z5545,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2565 u34 34),Z7339,(R Z2565 u34 34),(R Z2565 u34 34)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z187,Z3547,Z187,Z187⟩,⟨Z1030,Z4917,Z1030,Z1030⟩,⟨(R u121 Z2093 121),Z6380,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2697,(R (R Z7592 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z554 91),Z3825,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1208,Z5225,Z1208,Z1208⟩,⟨Z2248,(R (R Z6846 u34 34) u98 98),Z2248,Z2248⟩,⟨(R Z2884 u64 64),(R (R Z7757 u34 34) u98 98),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z704,Z4224,Z704,Z704⟩,⟨(R u91 Z1421 91),Z5416,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,(R (R Z7205 u34 34) u98 98),Z2414,Z2414⟩,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z868 65),Z4508,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u128 Z1642 128),Z5669,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2597,(R Z7373 u104 104),Z2597,Z2597⟩,(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u86 86),Z4588,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1817,Z5779,Z1817,Z1817⟩,⟨Z2646,(R (R Z7449 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),Z3645,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨(R (R Z1092 u69 69) u86 86),Z5022,(R (R Z1092 u69 69) u86 86),(R (R Z1092 u69 69) u86 86)⟩,⟨(R Z2164 u98 98),(R (R Z6554 u34 34) u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2784,(R (R Z7646 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨Z603,Z3881,Z603,Z603⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5316 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2269,(R Z7060 u104 104),Z2269,Z2269⟩,⟨(R u121 Z2931 121),(R Z7801 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z768,Z4308,Z768,Z768⟩,⟨Z1499,(R Z5464 u86 86),Z1499,Z1499⟩,⟨Z2446,(R (R Z7254 u34 34) u98 98),Z2446,Z2446⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3445,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z977 91),Z4652,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1854,Z5872,Z1854,Z1854⟩,⟨Z2662,Z7503,Z2662,Z2662⟩⟩,⟨⟨Z472,Z3722,Z472,Z472⟩,⟨Z1154,Z5111,Z1154,Z1154⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,⟨Z2836,Z7674,Z2836,Z2836⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4104,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1356 u94 94),Z5375,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2325,Z7113,Z2325,Z2325⟩,(R u57 Z2951 57)⟩,⟨⟨Z796,Z4372,Z796,Z796⟩,⟨(R u30 Z1520 30),(R Z5496 u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 Z2490 57),(R (R Z7297 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z161,Z3508,Z161,Z161⟩,⟨Z1013,Z4720,Z1013,Z1013⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6286,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2684,(R Z7539 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z508,Z3776,Z508,Z508⟩,⟨Z1194,Z5205,Z1194,Z1194⟩,⟨Z2232,(R Z6821 u104 104),Z2232,Z2232⟩,⟨Z2859,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z675,Z4176,Z675,Z675⟩,⟨(R u91 Z1390 91),Z5400,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2379 u102 102),Z7154,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u72 Z818 72),Z4448,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1586 91),Z5550,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,(R (R Z7356 u34 34) u98 98),Z2574,Z2574⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨Z300,Z3564,Z300,Z300⟩,⟨Z1035,Z4948,Z1035,Z1035⟩,⟨(R u121 Z2106 121),(R Z6462 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2732 101),(R Z7597 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3833,Z560,Z560⟩,⟨Z1216,Z5235,Z1216,Z1216⟩,⟨Z2253,(R Z6856 u104 104),Z2253,Z2253⟩,⟨Z2889,(R (R Z7763 u34 34) u98 98),Z2889,Z2889⟩⟩,⟨⟨(R u70 Z712 70),Z4240,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1425 91),(R Z5422 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,Z7218,Z2420,Z2420⟩,(R u128 Z3096 128)⟩,⟨⟨Z883,Z4524,Z883,Z883⟩,⟨(R Z1653 u94 94),Z5710,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2606,Z7384,Z2606,Z2606⟩,(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z934 u86 86),Z4604,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1825,Z5789,Z1825,Z1825⟩,⟨Z2650,(R Z7461 u104 104),Z2650,Z2650⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3658,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R u30 Z1097 30),Z5039,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z2169 u98 98),(R (R Z6561 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7650 u34 34) u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z607,Z3885,Z607,Z607⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5323 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2273,Z7078,Z2273,Z2273⟩,⟨(R u121 Z2935 121),(R Z7812 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z773,(R Z4324 u86 86),Z773,Z773⟩,⟨(R u30 Z1504 30),(R Z5468 u86 86),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2458 u64 64),(R Z7265 u104 104),(R Z2458 u64 64),(R Z2458 u64 64)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3469,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z4668,Z985,Z985⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6000 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2666,Z7509,Z2666,Z2666⟩⟩,⟨⟨Z482,Z3743,Z482,Z482⟩,⟨Z1170,Z5123,Z1170,Z1170⟩,⟨Z2220,(R (R Z6783 u34 34) u98 98),Z2220,Z2220⟩,⟨Z2841,Z7680,Z2841,Z2841⟩⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,⟨(R u27 Z1377 27),Z5379,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2345,Z2345⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z802 u8 8),Z4392,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1526 30),Z5525,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u121 Z2529 121),Z7311,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3519,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1018,Z4905,Z1018,Z1018⟩,⟨(R u101 Z1997 101),(R Z6317 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2689,Z7569,Z2689,Z2689⟩⟩,⟨⟨Z512,Z3789,Z512,Z512⟩,⟨Z1198,(R Z5212 u86 86),Z1198,Z1198⟩,⟨Z2236,Z6827,Z2236,Z2236⟩,⟨Z2865,(R (R Z7748 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨(R u30 Z683 30),Z4192,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1395 27),Z5404,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z7174,Z2388,Z2388⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z826,Z4464,Z826,Z826⟩,⟨(R u91 Z1596 91),Z5570,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R (R Z7360 u34 34) u98 98),Z2585,Z2585⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3577,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1040,(R Z4957 u86 86),Z1040,Z1040⟩,⟨Z2129,(R (R Z6534 u34 34) u98 98),Z2129,Z2129⟩,⟨(R u101 Z2740 101),(R Z7605 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z578,Z3859,Z578,Z578⟩,⟨(R Z1225 u8 8),Z5255,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2257,Z6865,Z2257,Z2257⟩,⟨(R u128 Z2896 128),(R Z7772 u104 104),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z725,Z4260,Z725,Z725⟩,⟨(R u91 Z1429 91),(R Z5428 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z7224,Z2430,Z2430⟩,Z3105⟩,⟨⟨Z901,Z4540,Z901,Z901⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨Z2623,(R (R Z7401 u34 34) u98 98),Z2623,Z2623⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z4560,Z908,Z908⟩,⟨Z1799,Z5768,Z1799,Z1799⟩,⟨Z2633,(R Z7426 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R u72 Z336 72),Z3613,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4988,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2143 u34 34),(R (R Z6544 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2753,Z7618,Z2753,Z2753⟩⟩,⟨⟨Z589,Z3864,Z589,Z589⟩,⟨(R u72 Z1235 72),Z5274,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2262,Z6879,Z2262,Z2262⟩,⟨(R u57 Z2916 57),Z7784,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,Z4280,Z739,Z739⟩,⟨(R u30 Z1455 30),(R Z5436 u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2435,Z7234,Z2435,Z2435⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z35,Z3418,Z35,Z35⟩,⟨(R u27 Z951 27),Z4624,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1836,Z5850,Z1836,Z1836⟩,⟨Z2655,Z7468,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3692,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1106 30),Z5084,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2193,(R Z6610 u104 104),Z2193,Z2193⟩,⟨Z2813,Z7656,Z2813,Z2813⟩⟩,⟨⟨Z613,Z4076,Z613,Z613⟩,⟨(R u30 Z1319 30),Z5353,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u101 Z2310 101),(R (R Z7097 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2942 121),Z7834,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z781,(R Z4344 u86 86),Z781,Z781⟩,⟨(R u30 Z1512 30),(R Z5477 u86 86),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2468,Z7272,Z2468,Z2468⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3475,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4688,Z1003,Z1003⟩,⟨(R u101 Z1895 101),(R (R Z6194 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2677,(R (R Z7525 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z497,Z3754,Z497,Z497⟩,⟨Z1184,Z5153,Z1184,Z1184⟩,⟨Z2225,Z6803,Z2225,Z2225⟩,⟨Z2850,(R (R Z7735 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R Z666 u69 69),Z4144,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1382 91),Z5386,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,(R (R Z7134 u34 34) u98 98),Z2365,Z2365⟩,(R u121 Z2978 121)⟩,⟨⟨Z809,Z4412,Z809,Z809⟩,⟨(R u27 Z1564 27),Z5542,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2556,(R (R Z7333 u34 34) u98 98),Z2556,Z2556⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3540,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1027,Z4913,Z1027,Z1027⟩,⟨Z2028,(R (R Z6362 u34 34) u98 98),Z2028,Z2028⟩,⟨Z2694,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u91 Z544 91),Z3822,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,(R Z5219 u86 86),Z1203,Z1203⟩,⟨Z2241,(R (R Z6843 u34 34) u98 98),Z2241,Z2241⟩,⟨Z2875,(R (R Z7754 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u70 Z699 70),Z4212,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u27 Z1401 27),Z5409,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7186,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z859 65),Z4488,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1620 30),Z5634,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2593 u98 98),(R Z7370 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3357,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z924,Z4576,Z924,Z924⟩,⟨Z1813,Z5776,Z1813,Z1813⟩,⟨Z2642,(R (R Z7446 u34 34) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3620,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1079,Z5014,Z1079,Z1079⟩,⟨Z2156,(R (R Z6550 u34 34) u98 98),Z2156,Z2156⟩,⟨Z2771,(R (R Z7643 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z595,Z3875,Z595,Z595⟩,⟨(R u72 Z1247 72),(R Z5313 u86 86),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2266,Z7049,Z2266,Z2266⟩,⟨(R u57 Z2926 57),(R Z7798 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z764,Z4296,Z764,Z764⟩,⟨(R Z1495 u94 94),(R Z5451 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2440,(R (R Z7251 u34 34) u98 98),Z2440,Z2440⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z970 91),Z4640,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1844 u34 34),Z5860,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2659,(R (R Z7491 u34 34) u98 98),Z2659,Z2659⟩⟩,⟨⟨Z455,Z3708,Z455,Z455⟩,⟨Z1148,(R Z5098 u86 86),Z1148,Z1148⟩,⟨Z2201,Z6745,Z2201,Z2201⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7663 u104 104),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z617,Z4092,Z617,Z617⟩,⟨Z1353,Z5363,Z1353,Z1353⟩,⟨(R u101 Z2317 101),Z7109,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z789,(R Z4360 u86 86),Z789,Z789⟩,⟨(R u30 Z1516 30),(R Z5488 u86 86),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u128 Z2477 128),Z7287,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z4708,Z1009,Z1009⟩,⟨(R u101 Z1901 101),(R Z6262 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2681,(R (R Z7529 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨Z504,Z3761,Z504,Z504⟩,⟨Z1189,Z5196,Z1189,Z1189⟩,⟨Z2229,Z6814,Z2229,Z2229⟩,⟨Z2856,(R (R Z7739 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,⟨(R u91 Z1387 91),Z5394,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,Z7141,Z2374,Z2374⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z814 72),Z4428,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1580 91),Z5547,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2567 u34 34),(R (R Z7353 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z191,Z3548,Z191,Z191⟩,⟨Z1031,Z4926,Z1031,Z1031⟩,⟨(R u121 Z2096 121),(R (R Z6410 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2698,(R (R Z7593 u34 34) u98 98),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1210,Z5228,Z1210,Z1210⟩,⟨Z2250,(R Z6848 u104 104),Z2250,Z2250⟩,⟨(R Z2885 u64 64),(R (R Z7759 u34 34) u98 98),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u70 Z706 70),Z4228,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1422 91),(R Z5419 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,(R Z7207 u104 104),Z2415,Z2415⟩,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z872 65),Z4512,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u128 Z1650 128),Z5689,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2600,(R Z7375 u104 104),Z2600,Z2600⟩,(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u86 86),Z4592,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1818,Z5780,Z1818,Z1818⟩,⟨Z2647,(R (R Z7450 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3649,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R Z1093 u69 69) u86 86),Z5026,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R Z2165 u98 98),(R (R Z6556 u34 34) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2790,(R (R Z7647 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨Z604,Z3882,Z604,Z604⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5317 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2270,Z7069,Z2270,Z2270⟩,⟨(R u121 Z2932 121),(R Z7803 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z770,Z4312,Z770,Z770⟩,⟨(R u30 Z1501 30),(R Z5465 u86 86),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2448,(R (R Z7255 u34 34) u98 98),Z2448,Z2448⟩,Z3155⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z979 91),Z4656,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1864,Z5981,Z1864,Z1864⟩,⟨Z2663,(R Z7504 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z475,Z3724,Z475,Z475⟩,⟨Z1156,Z5117,Z1156,Z1156⟩,⟨Z2214,Z6761,Z2214,Z2214⟩,⟨Z2837,Z7675,Z2837,Z2837⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4108,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1357,Z5376,Z1357,Z1357⟩,⟨Z2329,Z7114,Z2329,Z2329⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z798 u8 8),Z4380,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1521 30),(R Z5498 u86 86),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2516 121),(R Z7299 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3512,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1014,Z4724,Z1014,Z1014⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6288,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2685,(R Z7542 u104 104),Z2685,Z2685⟩⟩,⟨⟨Z509,Z3778,Z509,Z509⟩,⟨Z1195,(R Z5208 u86 86),Z1195,Z1195⟩,⟨Z2233,Z6823,Z2233,Z2233⟩,⟨Z2860,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u30 Z677 30),Z4180,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1391 91),Z5401,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2380 u102 102),Z7159,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u72 Z820 72),Z4452,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1590 91),Z5566,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2578,(R (R Z7357 u34 34) u98 98),Z2578,Z2578⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3572,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1036,(R Z4952 u86 86),Z1036,Z1036⟩,⟨(R u121 Z2109 121),(R Z6464 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u101 Z2734 101),Z7598,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3835,Z565,Z565⟩,⟨Z1219,Z5236,Z1219,Z1219⟩,⟨Z2254,(R Z6858 u104 104),Z2254,Z2254⟩,⟨(R u128 Z2890 128),(R (R Z7764 u34 34) u98 98),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u70 Z715 70),Z4244,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1426 91),(R Z5424 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R Z7219 u104 104),Z2421,Z2421⟩,(R u128 Z3097 128)⟩,⟨⟨Z894,Z4528,Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5711,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2613,Z7389,Z2613,Z2613⟩,(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z935 u86 86),Z4608,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1826,Z5793,Z1826,Z1826⟩,⟨Z2651,(R Z7462 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z406,Z3660,Z406,Z406⟩,⟨Z1099,Z5040,Z1099,Z1099⟩,⟨Z2170,(R (R Z6562 u34 34) u98 98),Z2170,Z2170⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7652 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5324 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2274,Z7080,Z2274,Z2274⟩,⟨(R u121 Z2936 121),(R Z7813 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z774,(R Z4328 u86 86),Z774,Z774⟩,⟨(R u30 Z1505 30),(R Z5469 u86 86),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2462,(R Z7266 u104 104),Z2462,Z2462⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3470,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z4672,Z989,Z989⟩,⟨(R Z1868 u98 98),Z6006,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2667,Z7510,Z2667,Z2667⟩⟩,⟨⟨Z484,Z3745,Z484,Z484⟩,⟨Z1175,Z5127,Z1175,Z1175⟩,⟨Z2221,(R Z6785 u104 104),Z2221,Z2221⟩,⟨Z2842,Z7682,Z2842,Z2842⟩⟩,⟨⟨Z650,Z4124,Z650,Z650⟩,⟨(R u91 Z1378 91),Z5380,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R (R Z7130 u34 34) u98 98),Z2348,Z2348⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z803 u8 8),Z4396,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R u121 Z2532 121),(R Z7312 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3521,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1019,(R Z4906 u86 86),Z1019,Z1019⟩,⟨(R u101 Z1998 101),(R Z6318 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2690,(R Z7570 u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u27 Z518 27),Z3811,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1199,(R Z5214 u86 86),Z1199,Z1199⟩,⟨Z2237,(R (R Z6839 u34 34) u98 98),Z2237,Z2237⟩,⟨Z2866,(R (R Z7749 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z684,(R Z4196 u86 86),Z684,Z684⟩,⟨(R u27 Z1397 27),Z5405,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,Z7175,Z2389,Z2389⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z830,Z4468,Z830,Z830⟩,⟨(R u91 Z1597 91),Z5575,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),(R Z7362 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3579,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1041,(R Z4959 u86 86),Z1041,Z1041⟩,⟨Z2130,(R (R Z6536 u34 34) u98 98),Z2130,Z2130⟩,⟨(R u101 Z2742 101),(R Z7606 u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z580,Z3860,Z580,Z580⟩,⟨(R Z1226 u8 8),Z5261,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2258,Z6870,Z2258,Z2258⟩,⟨Z2898,Z7777,Z2898,Z2898⟩⟩,⟨⟨Z726,Z4264,Z726,Z726⟩,⟨(R u91 Z1430 91),(R Z5429 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,(R (R Z7228 u34 34) u98 98),Z2431,Z2431⟩,(R u57 Z3106 57)⟩,⟨⟨Z904,Z4544,Z904,Z904⟩,⟨Z1773,Z5734,Z1773,Z1773⟩,⟨Z2626,(R Z7403 u104 104),Z2626,Z2626⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z4564,Z909,Z909⟩,⟨Z1801,Z5772,Z1801,Z1801⟩,⟨Z2636,Z7429,Z2636,Z2636⟩⟩,⟨⟨(R Z352 u69 69),Z3614,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4992,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2144,(R (R Z6545 u34 34) u98 98),Z2144,Z2144⟩,⟨Z2764,Z7619,Z2764,Z2764⟩⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,⟨(R u72 Z1237 72),Z5294,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2263,Z6881,Z2263,Z2263⟩,⟨(R u57 Z2917 57),Z7785,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z753,Z4284,Z753,Z753⟩,⟨Z1487,(R Z5437 u86 86),Z1487,Z1487⟩,⟨Z2436,(R (R Z7248 u34 34) u98 98),Z2436,Z2436⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z954 27),Z4628,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1837,Z5853,Z1837,Z1837⟩,⟨Z2656,Z7469,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z3694,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1108,(R Z5089 u86 86),Z1108,Z1108⟩,⟨Z2194,(R Z6612 u104 104),Z2194,Z2194⟩,⟨Z2815,(R Z7660 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z614,Z4080,Z614,Z614⟩,⟨(R u30 Z1324 30),Z5356,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2311 101),(R Z7099 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2945 121),Z7849,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z783,(R Z4348 u86 86),Z783,Z783⟩,⟨(R u30 Z1513 30),(R Z5481 u86 86),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u128 Z2471 128),Z7275,(R u128 Z2471 128),(R u128 Z2471 128)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z4696,Z1005,Z1005⟩,⟨(R u101 Z1896 101),(R (R Z6196 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2678,(R (R Z7526 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z498,Z3755,Z498,Z498⟩,⟨Z1186,Z5174,Z1186,Z1186⟩,⟨Z2226,(R (R Z6808 u34 34) u98 98),Z2226,Z2226⟩,⟨Z2853,(R (R Z7736 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1383 91),Z5387,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,(R (R Z7135 u34 34) u98 98),Z2367,Z2367⟩,(R u121 Z2979 121)⟩,⟨⟨Z810,Z4416,Z810,Z810⟩,⟨(R u27 Z1566 27),Z5543,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2562 u34 34),Z7334,(R Z2562 u34 34),(R Z2562 u34 34)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3545,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1028,Z4914,Z1028,Z1028⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z6364 u34 34) u98 98),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2695,(R (R Z7590 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z548 91),Z3823,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1205,(R Z5221 u86 86),Z1205,Z1205⟩,⟨Z2242,(R (R Z6844 u34 34) u98 98),Z2242,Z2242⟩,⟨Z2878,(R (R Z7755 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨Z701,Z4216,Z701,Z701⟩,⟨(R u27 Z1403 27),Z5412,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2408 u39 39) u45 45),(R (R Z7192 u34 34) u98 98),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,Z3076⟩,⟨⟨(R u65 Z862 65),Z4492,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R Z1631 u64 64),Z5665,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2594,(R Z7371 u104 104),Z2594,Z2594⟩,(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,Z4580,Z925,Z925⟩,⟨Z1814,Z5777,Z1814,Z1814⟩,⟨Z2644,(R (R Z7447 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z384 72),Z3642,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1089 u69 69) u86 86),Z5017,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z2159,(R (R Z6552 u34 34) u98 98),Z2159,Z2159⟩,⟨(R Z2775 u53 53),(R (R (R Z7644 u34 34) u98 98) u104 104),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z598,Z3876,Z598,Z598⟩,⟨(R Z1249 u86 86),(R Z5314 u86 86),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2267,Z7050,Z2267,Z2267⟩,⟨(R u57 Z2929 57),(R Z7799 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z765,Z4300,Z765,Z765⟩,⟨(R Z1496 u94 94),(R Z5454 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2442,(R (R Z7252 u34 34) u98 98),Z2442,Z2442⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3441,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),Z4644,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1852,Z5861,Z1852,Z1852⟩,⟨Z2660,Z7492,Z2660,Z2660⟩⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨Z1151,(R Z5100 u86 86),Z1151,Z1151⟩,⟨Z2203,(R (R Z6754 u34 34) u98 98),Z2203,Z2203⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7664 u104 104),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z630,Z4096,Z630,Z630⟩,⟨(R Z1354 u94 94),Z5373,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2320 101),(R Z7110 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z790,(R Z4364 u86 86),Z790,Z790⟩,⟨(R u30 Z1518 30),(R Z5491 u86 86),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u128 Z2480 128),Z7288,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3225⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨Z1011,Z4712,Z1011,Z1011⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6264 u104 104),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2682,(R Z7531 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z506,Z3762,Z506,Z506⟩,⟨Z1190,Z5198,Z1190,Z1190⟩,⟨Z2230,Z6815,Z2230,Z2230⟩,⟨Z2857,(R (R (R Z7741 u34 34) u98 98) u104 104),Z2857,Z2857⟩⟩,⟨⟨Z672,Z4164,Z672,Z672⟩,⟨(R u91 Z1388 91),Z5397,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2376 u102 102),(R Z7146 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z815,Z4432,Z815,Z815⟩,⟨(R u91 Z1584 91),Z5548,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2568,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2568,Z2568⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z3550,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1033,(R Z4937 u86 86),Z1033,Z1033⟩,⟨(R u121 Z2100 121),(R (R Z6454 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2699,(R (R Z7594 u34 34) u98 98),Z2699,Z2699⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,Z5229,Z1212,Z1212⟩,⟨Z2251,Z6849,Z2251,Z2251⟩,⟨Z2886,(R (R Z7760 u34 34) u98 98),Z2886,Z2886⟩⟩,⟨⟨(R u70 Z708 70),Z4232,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1423 91),(R Z5420 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2417,Z7212,Z2417,Z2417⟩,Z3093⟩,⟨⟨(R u65 Z875 65),Z4516,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u128 Z1651 128),Z5690,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2601,Z7377,Z2601,Z2601⟩,(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u86 86),Z4596,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1823,Z5783,Z1823,Z1823⟩,⟨Z2648,(R (R Z7451 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z3651,(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨(R Z1094 u69 69),Z5029,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z2167 u98 98),(R (R Z6558 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R Z2800 u102 102),(R (R Z7648 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z605,Z3883,Z605,Z605⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5320 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2271,(R (R Z7072 u34 34) u98 98),Z2271,Z2271⟩,⟨(R u121 Z2933 121),(R Z7808 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z771,(R Z4316 u86 86),Z771,Z771⟩,⟨(R u30 Z1502 30),(R Z5466 u86 86),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2450,(R Z7257 u104 104),Z2450,Z2450⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3447,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z4660,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5990 u34 34) u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2664,Z7506,Z2664,Z2664⟩⟩,⟨⟨Z480,Z3727,Z480,Z480⟩,⟨Z1158,Z5119,Z1158,Z1158⟩,⟨Z2217,(R (R Z6769 u34 34) u98 98),Z2217,Z2217⟩,⟨Z2838,Z7678,Z2838,Z2838⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4112,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1358 u94 94),Z5377,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2341,Z7115,Z2341,Z2341⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z799 u8 8),Z4384,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1522 30),(R Z5507 u86 86),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u121 Z2523 121),Z7303,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3515,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1015,Z4728,Z1015,Z1015⟩,⟨(R u101 Z1995 101),(R (R Z6310 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2687,Z7557,Z2687,Z2687⟩⟩,⟨⟨Z510,Z3780,Z510,Z510⟩,⟨Z1196,(R Z5209 u86 86),Z1196,Z1196⟩,⟨Z2234,Z6824,Z2234,Z2234⟩,⟨Z2862,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2862,Z2862⟩⟩,⟨⟨Z678,Z4184,Z678,Z678⟩,⟨(R u91 Z1392 91),Z5402,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2381 u102 102),Z7160,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u72 Z821 72),Z4456,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1591 91),Z5568,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2580,(R (R Z7358 u34 34) u98 98),Z2580,Z2580⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3574,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1037,(R Z4953 u86 86),Z1037,Z1037⟩,⟨Z2112,Z6480,Z2112,Z2112⟩,⟨(R u101 Z2736 101),Z7599,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z570,Z3854,Z570,Z570⟩,⟨(R Z1222 u8 8),Z5245,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2255,(R Z6859 u104 104),Z2255,Z2255⟩,⟨Z2892,(R (R Z7766 u34 34) u98 98),Z2892,Z2892⟩⟩,⟨⟨(R Z720 u94 94),Z4252,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1427 91),(R Z5425 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z7221,Z2427,Z2427⟩,Z3098⟩,⟨⟨Z896,Z4532,Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5712,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2616,Z7392,Z2616,Z2616⟩,(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z4612,Z936,Z936⟩,⟨Z1827,Z5799,Z1827,Z1827⟩,⟨Z2652,(R Z7463 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z411 1),Z3689,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1100 30),Z5069,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2175,(R (R Z6564 u34 34) u98 98),Z2175,Z2175⟩,⟨(R (R Z2805 u86 86) u102 102),Z7653,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5326 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2275,(R (R Z7085 u34 34) u98 98),Z2275,Z2275⟩,⟨(R u121 Z2939 121),Z7818,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z775,(R Z4332 u86 86),Z775,Z775⟩,⟨(R u30 Z1507 30),(R Z5470 u86 86),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u128 Z2464 128),(R Z7267 u104 104),(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3471,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨(R Z1869 u104 104),(R (R Z6130 u34 34) u98 98),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2674,(R (R Z7522 u34 34) u98 98),Z2674,Z2674⟩⟩,⟨⟨Z485,Z3750,Z485,Z485⟩,⟨Z1176,Z5132,Z1176,Z1176⟩,⟨Z2222,Z6794,Z2222,Z2222⟩,⟨Z2843,Z7683,Z2843,Z2843⟩⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,⟨(R u91 Z1379 91),Z5381,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2352 u45 45),(R (R Z7131 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u72 Z805 72),Z4400,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1554 27),Z5529,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,(R (R Z7322 u34 34) u98 98),Z2537,Z2537⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3522,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1022,Z4907,Z1022,Z1022⟩,⟨(R u101 Z1999 101),(R Z6319 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2691,Z7573,Z2691,Z2691⟩⟩,⟨⟨(R u27 Z522 27),Z3817,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1200,(R Z5215 u86 86),Z1200,Z1200⟩,⟨Z2238,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2238,Z2238⟩,⟨Z2869,(R (R Z7750 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u30 Z687 30),Z4200,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1398 27),Z5406,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,(R (R Z7178 u34 34) u98 98),Z2392,Z2392⟩,Z3052⟩,⟨⟨(R u1 Z833 1),Z4472,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1598 91),Z5576,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u98 98),Z7364,(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3598,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1042,(R Z4962 u86 86),Z1042,Z1042⟩,⟨(R Z2138 u34 34),(R (R (R Z6538 u34 34) u98 98) u104 104),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u101 Z2745 101),(R Z7607 u104 104),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z582,Z3861,Z582,Z582⟩,⟨(R Z1227 u8 8),Z5269,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2259,Z6874,Z2259,Z2259⟩,⟨(R u128 Z2900 128),Z7778,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z727,Z4268,Z727,Z727⟩,⟨Z1446,(R Z5430 u86 86),Z1446,Z1446⟩,⟨Z2432,Z7229,Z2432,Z2432⟩,(R u57 Z3112 57)⟩,⟨⟨Z905,Z4548,Z905,Z905⟩,⟨(R (R Z1787 u33 33) u39 39),Z5761,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2627,(R (R Z7413 u34 34) u98 98),Z2627,Z2627⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35190 ok35190)
