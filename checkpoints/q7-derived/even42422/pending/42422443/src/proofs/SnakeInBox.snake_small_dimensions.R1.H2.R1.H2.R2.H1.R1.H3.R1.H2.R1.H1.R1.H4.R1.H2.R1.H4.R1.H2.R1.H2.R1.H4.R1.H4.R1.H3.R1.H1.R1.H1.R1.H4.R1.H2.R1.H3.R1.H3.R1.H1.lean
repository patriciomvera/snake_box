import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s25824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971125033140276) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 9372081002112122585152) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695887) (lf 103364025614356) (lf 1695887) (lf 1695887)) (lf 2056419)) (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 11745468585) (lf 720657307662549012) (lf 11745468585) (lf 11745468585)) (node (lf 6241869851) (lf 8117459195324550135844) (lf 6241869851) (lf 6241869851)) (lf 70927023726687)) (node (node (lf 12416393365) (lf 138555109113976) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 6051198663690790535176) (lf 16711688377) (lf 16711688377)) (lf 141302345490593) (lf 3260687)) (node (node (lf 8117414155484147122316) (lf 8855464068462118993960) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325087) (lf 7305757406889440149516) (lf 12819325087) (lf 12819325087)) (lf 16846282987) (lf 3309933))) (node (node (node (lf 1597575) (lf 1080971125838446656) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 9371981940512506298464) (lf 2751766537) (lf 2751766537)) (node (lf 14430150867) (lf 6936696432321592819738) (lf 14430150867) (lf 14430150867)) (lf 16980549861)) (node (node (lf 95668115988614) (lf 125355869110316) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482931) (lf 1112518861070893088) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 120959567364166) (lf 68725718556701) (lf 68725718556701)) (lf 70927023808609)) (node (node (lf 981886983818403986) (lf 8855446047466539712540) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 8117414143935113560072) (lf 1548349) (lf 1548349)) (lf 7315693605) (lf 3326241)) (node (node (lf 122606352326799) (lf 8412526040109193527340) (lf 122606352326799) (lf 122606352326799)) (node (lf 17248559289) (lf 9445723834631716569100) (lf 17248559289) (lf 17248559289)) (lf 1080994218402152620) (lf 3309953))) (node (node (node (lf 11074117765) (lf 1035951072684589152) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 9372026979807314968678) (lf 59926403915789) (lf 59926403915789)) (node (lf 14967038163) (lf 8191345245313766752282) (lf 14967038163) (lf 14967038163)) (lf 8523833403)) (node (node (lf 83417800140907063963435012) (lf 136352327729216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 14899634270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1135030266232471708) (lf 8707854103567829532742) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 116061638510497148122693696)) (node (node (lf 33537319477261) (lf 8486511167091189219358) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 5682263784414951669772) (lf 68723570810925) (lf 68723570810925)) (lf 1108016365720617126) (lf 3211591)) (node (node (lf 18144022470681) (lf 9150611975841031946284) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486430125394151096454) (lf 90169483231246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192058031) (lf 878307490923020316))) (node (node (node (lf 7305658333200028598407) (lf 1135033563021803622) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218125) (lf 846775145632071692) (lf 15906218125) (lf 15906218125)) (node (lf 15101239449) (lf 8117459193125526880288) (lf 15101239449) (lf 15101239449)) (lf 139105067180221)) (node (node (lf 10671546515) (lf 126458870415456) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 5682227753418909384712) (lf 2023615) (lf 2023615)) (lf 8265145767599913156766) (lf 3350935)) (node (node (lf 121506572230797) (lf 7084387486198430908456) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971885) (lf 6051252709085342334988) (lf 139100905971885) (lf 139100905971885)) (lf 8120999977) (lf 3195229)) (node (node (lf 1008911880453062808) (lf 9371972909123995729972) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1794255) (lf 6936669407425293664276) (lf 1794255) (lf 1794255)) (lf 17248952559) (lf 1008913530189774888)))) (node (node (node (node (lf 155655) (lf 878307492936286266) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 9150611991234194735176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040845519) (lf 120956211920916) (lf 16040845519) (lf 16040845519)) (lf 1859763)) (node (node (lf 9887652997285959254020) (lf 109961766567966) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174817455) (lf 1112492471986126868) (lf 16174817455) (lf 16174817455)) (node (lf 16846135515) (lf 8707854084876131860516) (lf 16846135515) (lf 16846135515)) (lf 140204578824415)) (node (node (lf 6789122479188201341064) (lf 7084261378811794538524) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9150449853405299277976) (lf 84671522357256) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 17248821469) (lf 3227925)) (node (node (lf 52229017165851) (lf 8855473075661373751336) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 120955675049996) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 3260783))) (node (node (node (lf 873787397950718084) (lf 1026930679290298440) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749833) (lf 9298276029010826690656) (lf 11342749833) (lf 11342749833)) (node (lf 1744981) (lf 103364428267546) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 927837191354310790) (lf 109963242962996) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 12013830180) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 140750776959046) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023611969)) (node (node (lf 18143888236557) (lf 8486529180390187106332) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 122054918258696) (lf 68723839311931) (lf 68723839311931)) (lf 1099008066820260004) (lf 3506485)) (node (node (lf 105014032031887) (lf 9297996777246626889772) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 9445795892225754628108) (lf 1630403) (lf 1630403)) (lf 1957999) (lf 13087801408))) (node (node (node (lf 4764803079) (lf 1135030259721961539) (lf 4764803079) (lf 4764803079)) (node (lf 1417357) (lf 9372081032898448162936) (lf 1417357) (lf 1417357)) (node (lf 14967038103) (lf 6936714450018637217824) (lf 14967038103) (lf 14967038103)) (lf 16980598971)) (node (node (lf 99516339658901) (lf 125357748158536) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 16577822828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701855) (lf 9445804931310846591046) (lf 69825498701855) (lf 69825498701855)) (lf 141304358904033)) (node (node (lf 51129237020685) (lf 8855473070163815612446) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 7305577262904345001996) (lf 139101174472891) (lf 139101174472891)) (lf 6913040457) (lf 3342663)) (node (node (lf 35736342732825) (lf 9371981911925203976236) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646791) (lf 122055320911886) (lf 1646791) (lf 1646791)) (lf 9372026984762366017710) (lf 878300893987373086))) (node (node (node (lf 9740205152082650513412) (lf 1135043458626453624) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1112510063635562508) (lf 1433647) (lf 1433647)) (node (lf 16711950537) (lf 8781641058972081029152) (lf 16711950537) (lf 16711950537)) (lf 141304224522429)) (node (node (lf 14429642887) (lf 139653010145376) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 76974940848136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1843297) (lf 3211529)) (node (node (lf 121506840682645) (lf 8412580081105698816040) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298023808194401697964) (lf 8117288045344570212364) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7583899689) (lf 3342685)) (node (node (lf 1368227) (lf 8412724209487914467392) (lf 1368227) (lf 1368227)) (node (lf 1925339) (lf 6051252713483388846100) (lf 1925339) (lf 1925339)) (lf 17248952557) (lf 1116999921246863400)))) (node (node (node (node (lf 548883) (lf 1080971125435793466) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 9150666034429723279432) (lf 3154452519) (lf 3154452519)) (node (lf 16175079631) (lf 140747421515796) (lf 16175079631) (lf 16175079631)) (lf 8389566549)) (node (node (lf 11544002701) (lf 131951999451166) (lf 11544002701) (lf 11544002701)) (node (lf 16174817449) (lf 806232304564568090) (lf 16174817449) (lf 16174817449)) (node (lf 14967070875) (lf 120958896275516) (lf 14967070875) (lf 14967070875)) (lf 9445881518900173848766)) (node (node (lf 85232590957989897477251082) (lf 7379454319987958022172) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819341499) (lf 87970057289736) (lf 12819341499) (lf 12819341499)) (lf 1843361) (lf 3195163)) (node (node (lf 52228882915343) (lf 9150666016837537234984) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575613) (lf 140746884644876) (lf 12953575613) (lf 12953575613)) (lf 13429788193594314407980) (lf 3359091))) (node (node (node (lf 2483101701) (lf 1135017070347386952) (lf 2483101701) (lf 2483101701)) (node (lf 102266259734690) (lf 9150621013826612281444) (lf 102266259734690) (lf 102266259734690)) (node (lf 14295916693) (lf 8781496940485470027802) (lf 14295916693) (lf 14295916693)) (lf 2040055)) (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 12617932860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218709) (lf 140752253354076) (lf 139103322218709) (lf 139103322218709)) (lf 70926889525345)) (node (node (lf 33537051025429) (lf 9150620974244193681436) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 8191345235418162102280) (lf 68723570860077) (lf 68723570860077)) (lf 134156258156708) (lf 3506491)) (node (node (lf 122608365592719) (lf 9371810775139363586092) (lf 122608365592719) (lf 122608365592719)) (node (lf 56630687899719) (lf 8781316789903305113614) (lf 56630687899719) (lf 56630687899719)) (lf 69826438324271) (lf 15436636262))) (node (node (node (lf 10134560903) (lf 1144037463741677664) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 16577003528) (lf 15906218149) (lf 15906218149)) (node (lf 15101255881) (lf 103364830920736) (lf 15101255881) (lf 15101255881)) (lf 16846119099)) (node (node (lf 7822122132367603810436) (lf 138551887888456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 16577839214) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 9445795936206219739228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224686305)) (node (node (lf 85837127663781805736280076) (lf 8486276985408123666472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 6051225687487578062860) (lf 139100906021021) (lf 139100906021021)) (lf 7584145449) (lf 3260747)) (node (node (lf 106113677910173) (lf 9372062976718496792620) (lf 106113677910173) (lf 106113677910173)) (node (lf 745551) (lf 8191246159524894654478) (lf 745551) (lf 745551)) (lf 9372022478413690945710) (lf 1080971123556745246))) (node (node (node (lf 900803497552822404) (lf 125354526933016) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1958063) (lf 1071955127001006092) (lf 1958063) (lf 1958063)) (node (lf 1117015867253227720) (lf 103365099356196) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139104127525053)) (node (node (lf 10330428896601853558792) (lf 139653278580836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 8781280757807751200776) (lf 4362543129) (lf 4362543129)) (lf 70925010313249) (lf 3195149)) (node (node (lf 103914386137229) (lf 8486403086197690269736) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808193998979228) (lf 90169349013516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13282196226605658472488) (lf 3318163)) (node (node (lf 55528357437477) (lf 9298167925027583557696) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731143) (lf 8191075026037589147668) (lf 7449731143) (lf 7449731143)) (lf 2023669) (lf 878307491996762156)))) (node (node (node (node (lf 1335429) (lf 954870336271843392) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 9150612004428334268512) (lf 15503581351) (lf 15503581351)) (node (lf 16107815112) (lf 8707854076080038838292) (lf 16107815112) (lf 16107815112)) (lf 16980582645)) (node (node (lf 9961593097067773902854) (lf 125355600674856) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131954281660584) (lf 806234503990509600) (lf 131954281660584) (lf 131954281660584)) (node (lf 1810525) (lf 140750105870396) (lf 1810525) (lf 1810525)) (lf 70927023841393)) (node (node (lf 120409073901723) (lf 9150341751067296202780) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 8781388844198808289288) (lf 138001394393243) (lf 138001394393243)) (lf 15772475619) (lf 3490077)) (node (node (lf 122606352326811) (lf 8412499018511429255212) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557171361) (lf 9445624755439914237964) (lf 106115557171361) (lf 106115557171361)) (lf 139104127639781) (lf 3416479))) (node (node (node (lf 9463472261) (lf 1144030866671910996) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124066) (lf 9372063007504822370404) (lf 128655344124066) (lf 128655344124066)) (node (lf 16443416725) (lf 129752707727386) (lf 16443416725) (lf 16443416725)) (lf 2039929)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 13289021510) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520916) (lf 130857722298476) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926621089857)) (node (node (lf 51131384569883) (lf 9298275991627431346204) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 8781650052977196253192) (lf 68723839311925) (lf 68723839311925)) (lf 131407143297191) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 8855446056262632734764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217821735768159698950) (lf 87970459942926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110621361578709332567638062) (lf 878307490654584856))) (node (node (node (lf 11208351879) (lf 1135032463510175844) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 1112473779751305228) (lf 12684992677) (lf 12684992677)) (node (lf 14430052505) (lf 122056528871456) (lf 14430052505) (lf 14430052505)) (lf 70926889492541)) (node (node (lf 7822230220957885309060) (lf 123159664394326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466535) (lf 1062958375723958342) (lf 1466535) (lf 1466535)) (lf 123710025162911) (lf 9482770506747171700960)) (node (node (lf 121506840682651) (lf 6862999535715749363752) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557073053) (lf 8117261023746805940236) (lf 106115557073053) (lf 106115557073053)) (lf 8121098341) (lf 3391829)) (node (node (lf 1008894837821505688) (lf 8486511179185817124916) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 876611) (lf 8707863079980758712334) (lf 876611) (lf 876611)) (lf 8657969263) (lf 878300894658461736))) (node (node (node (lf 900812294652502148) (lf 102265050841116) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040452239) (lf 806234502782550030) (lf 16040452239) (lf 16040452239)) (node (lf 1117015867253129368) (lf 122056797306916) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445872513899808129212)) (node (node (lf 10268893321) (lf 139653412798566) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 8781289765007005958152) (lf 12416622745) (lf 12416622745)) (lf 1843423) (lf 3326221)) (node (node (lf 6936696433977169445004) (lf 8412724196293774934056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575611) (lf 8707601870102859120652) (lf 12953575611) (lf 12953575611)) (lf 15906726115) (lf 3309929)) (node (node (lf 88255274378863047984037892) (lf 9298239982621621616704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731087) (lf 90169885884436) (lf 7449731087) (lf 7449731087)) (lf 2007219) (lf 878304193998700596))))) (node (node (node (node (node (lf 155653) (lf 1116999922052169780) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 8486511190180933402696) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972615) (lf 7305757411287486660628) (lf 14966972615) (lf 14966972615)) (lf 2056403)) (node (node (lf 1206980094170578948) (lf 131951865233436) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16174669997) (lf 720657312225951764) (lf 16174669997) (lf 16174669997)) (node (lf 6376087579) (lf 8191246171619522560036) (lf 6376087579) (lf 6376087579)) (lf 115457138711704186634747966)) (node (node (lf 10805780617) (lf 139654620758136) (lf 10805780617) (lf 10805780617)) (node (lf 12416524441) (lf 6936642379230459625480) (lf 12416524441) (lf 12416524441)) (lf 1843421) (lf 3293455)) (node (node (lf 8117414157133615890572) (lf 9150611973642008690728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325179) (lf 8117414146134136815628) (lf 17114325179) (lf 17114325179)) (lf 1958123) (lf 3342701))) (node (node (node (lf 1335443) (lf 1116999922857476160) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 9150666047623862812768) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 87971265249306) (lf 14698602707) (lf 14698602707)) (lf 16980549845)) (node (node (lf 113260302033030) (lf 126455380754476) (lf 113260302033030) (lf 113260302033030)) (node (lf 1532083) (lf 1071955128343183392) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 122059079008326) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023808577)) (node (node (lf 981886983952621714) (lf 9150593952646429409308) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 8781496930589865377800) (lf 35738222026805) (lf 35738222026805)) (lf 130307497681061) (lf 3309861)) (node (node (lf 122608365609119) (lf 8486313016404165951532) (lf 122608365609119) (lf 122608365609119)) (node (lf 17248559265) (lf 8707863078881247084556) (lf 17248559265) (lf 17248559265)) (lf 1135039063399415980) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 1080987063388209219) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723149) (lf 9298276037806919712880) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134471) (lf 8707854079378573721626) (lf 14430134471) (lf 14430134471)) (lf 17114833147)) (node (node (lf 99516071190675) (lf 138551351017536) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 14899142750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 8781641079862801956934) (lf 1826911) (lf 1826911)) (lf 141304359002361)) (node (node (lf 51129505521677) (lf 8855446048566051340318) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714830349899516968988) (lf 5903624713299868942348) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 9076870067985174806694) (lf 3227975)) (node (node (lf 35736342749213) (lf 9298185928430976794668) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486466157489704943750) (lf 103363622961166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203907735759) (lf 1080971123422527516))) (node (node (node (lf 1122313) (lf 1117024662070427760) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 12013633548) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711852233) (lf 8707755003485306273824) (lf 16711852233) (lf 16711852233)) (lf 139105067049149)) (node (node (lf 14429642899) (lf 131956428636256) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 5903588682303826657288) (lf 1368215) (lf 1368215)) (lf 9371954918371161194654) (lf 3547567)) (node (node (lf 121508719730843) (lf 8412553059507934543912) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 6936696424625011425292) (lf 139100905971869) (lf 139100905971869)) (lf 6778593321) (lf 3244381)) (node (node (lf 11208532131) (lf 9371981916323250487348) (lf 11208532131) (lf 11208532131)) (node (lf 1925327) (lf 84672327663636) (lf 1925327) (lf 1925327)) (lf 17248952559) (lf 1026927928699289640)))) (node (node (node (node (lf 548871) (lf 954870335869190202) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 8855473093253559795784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972559) (lf 122055723565076) (lf 14966972559) (lf 14966972559)) (lf 1728691)) (node (node (lf 94568470126724) (lf 117658348077086) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953428137) (lf 12013699092) (lf 12953428137) (lf 12953428137)) (node (lf 14832853147) (lf 8781641061171104284708) (lf 14832853147) (lf 14832853147)) (lf 9445881521099734106334)) (node (node (lf 1269787) (lf 8486213928416270598172) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8117261021547782684680) (lf 1531963) (lf 1531963)) (lf 15101304993) (lf 3375385)) (node (node (lf 18144022421519) (lf 9150620980841263448104) (lf 18144022421519) (lf 18144022421519)) (node (lf 1581121) (lf 122055186694156) (lf 1581121) (lf 1581121)) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 1089541) (lf 1035937878545055816) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 9372063005305799114848) (lf 101716168319113) (lf 101716168319113)) (node (lf 1531287651155091538) (lf 7305757414586021543962) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16443416757)) (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 16577232932) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218715) (lf 122060555403356) (lf 139103322218715) (lf 139103322218715)) (lf 70926889590897)) (node (node (lf 33537319477275) (lf 8855464061865049227292) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 129751499767816) (lf 33539064504365) (lf 33539064504365)) (lf 129757741858980) (lf 3522869)) (node (node (lf 122606218076303) (lf 8412580083304722071596) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 9445804899425009385484) (lf 1728707) (lf 1728707)) (lf 62129856929839) (lf 13423370312))) (node (node (node (lf 1543626759) (lf 1135030264486920288) (lf 1543626759) (lf 1543626759)) (node (lf 1941677) (lf 1112466082901360648) (lf 1941677) (lf 1941677)) (node (lf 14430036119) (lf 90170691190816) (lf 14430036119) (lf 14430036119)) (lf 17114816747)) (node (node (lf 99516071190661) (lf 126457259802696) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123072213014) (lf 15972810803) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 8707863122861712195676) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751857)) (node (node (lf 51131384569877) (lf 9372026940224896368670) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399665309) (lf 8117234002149041668108) (lf 103916399665309) (lf 103916399665309)) (lf 6913040425) (lf 3162443)) (node (node (lf 10625756950164884652056) (lf 9150666019036560490540) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 13490512009) (lf 129751902421006) (lf 13490512009) (lf 13490512009)) (lf 8855513644349823500462) (lf 878307491057238046))) (node (node (node (lf 79791760605869319544422404) (lf 1144050657881211000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433767) (lf 999897532962947084) (lf 1433767) (lf 1433767)) (node (lf 15101141145) (lf 8707863089876363362336) (lf 15101141145) (lf 15101141145)) (lf 139104664527069)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 7305541231908302716936) (lf 4362543157) (lf 4362543157)) (lf 70925010329693) (lf 3227913)) (node (node (lf 103914654638221) (lf 9150449844055423057960) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697948) (lf 8191075021639542636556) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120770601) (lf 3162463)) (node (node (lf 1859747) (lf 8486511185782886891584) (lf 1859747) (lf 1859747)) (node (lf 128657491869890) (lf 6936696429023057936404) (lf 128657491869890) (lf 128657491869890)) (lf 1974509) (lf 1135014319756378152)))) (node (node (node (node (lf 548899) (lf 1116999922454822970) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 9372026963314640552008) (lf 11745435815) (lf 11745435815)) (node (lf 16175079625) (lf 8117459186528457113620) (lf 16175079625) (lf 16175079625)) (lf 8389566517)) (node (node (lf 94568470126724) (lf 139648580960286) (lf 94568470126724) (lf 94568470126724)) (node (lf 105564794618024) (lf 806234503587856410) (lf 105564794618024) (lf 105564794618024)) (node (lf 14698569883) (lf 122058407919676) (lf 14698569883) (lf 14698569883)) (lf 9408965512754617893054)) (node (node (lf 102815008792731) (lf 8412471988117571960860) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 8117288043145546956808) (lf 105016045559963) (lf 105016045559963)) (lf 17248821409) (lf 3244315)) (node (node (lf 88521357615255) (lf 9372026945722454507560) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575585) (lf 8117459182130410602508) (lf 12953575585) (lf 12953575585)) (lf 13429788191944845590572) (lf 3252619))) (node (node (node (lf 1409392645) (lf 1080980471888609364) (lf 1409392645) (lf 1409392645)) (node (lf 128654538801314) (lf 9150666049822886068324) (lf 128654538801314) (lf 128654538801314)) (node (lf 121510330785941) (lf 108861986488346) (lf 121510330785941) (lf 121510330785941)) (lf 2089207)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 16577429564) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890928797) (lf 129757271130206) (lf 123709890928797) (lf 123709890928797)) (lf 70926889525313)) (node (node (lf 51129237069845) (lf 9371981903129110954012) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860061) (lf 8707854069482969071624) (lf 68723570860061) (lf 68723570860061)) (lf 1892455) (lf 3522875)) (node (node (lf 7010483411371519295630) (lf 8486403088396713525292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821735768226848834) (lf 84671925010446) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 69826438291503) (lf 16107724912))) (node (node (node (lf 11208302727) (lf 1035953271707844708) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 1062947927477813256) (lf 12684992653) (lf 12684992653)) (node (lf 16711950551) (lf 8117414157129253093408) (lf 16711950551) (lf 16711950551)) (lf 2072701)) (node (node (lf 7822230220957885309074) (lf 139651399532616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515671) (lf 17181335680) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 9445804943405474496604) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224686273)) (node (node (lf 88521223397525) (lf 9150359772062875484200) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557138605) (lf 6936669403027247153164) (lf 106115557138605) (lf 106115557138605)) (lf 8121016393) (lf 3293515)) (node (node (lf 123705863954589) (lf 9372080991117006307372) (lf 123705863954589) (lf 123705863954589)) (node (lf 876623) (lf 8707754993589701623822) (lf 876623) (lf 876623)) (lf 1974385) (lf 1116999920575774750))) (node (node (node (lf 900812293645844612) (lf 136349643374616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745419407) (lf 1112519959240359948) (lf 11745419407) (lf 11745419407)) (node (lf 1008923978503880856) (lf 8117414159328276348964) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9445872513900345131228)) (node (node (lf 88520954929301) (lf 131956831289446) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825541145) (lf 9445363544462503018504) (lf 3825541145) (lf 3825541145)) (lf 15101321437) (lf 3244301)) (node (node (lf 121506572181645) (lf 8855337967672552390696) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341791) (lf 7305649320498383061004) (lf 4228341791) (lf 4228341791)) (lf 1925227) (lf 3342687)) (node (node (lf 55528894308389) (lf 9371954901322555981888) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302181903) (lf 8781370836397368541204) (lf 5302181903) (lf 5302181903)) (lf 2056437) (lf 1026927928967725100)))) (node (node (node (node (lf 1597573) (lf 1008913531800387648) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 9298185957018279116896) (lf 15503515783) (lf 15503515783)) (node (lf 16107962574) (lf 8707863083279293595668) (lf 16107962574) (lf 16107962574)) (lf 16712114405)) (node (node (lf 9961593105863866925062) (lf 126455112319016) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131954281644200) (lf 12013797408) (lf 131954281644200) (lf 131954281644200)) (node (lf 53332555816989) (lf 8117459208518689669180) (lf 53332555816989) (lf 53332555816989)) (lf 70927023841377)) (node (node (lf 837756402579759250) (lf 8855337961075482624028) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 9445471630853560107016) (lf 12819325083) (lf 12819325083)) (lf 15504007331) (lf 3178785)) (node (node (lf 88521357582479) (lf 6862999537914772619308) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953559201) (lf 8191345237617185357836) (lf 12953559201) (lf 12953559201)) (lf 139104396091621) (lf 3383707))) (node (node (node (lf 10000343173) (lf 1080981571400237142) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9372081021903331885156) (lf 1417261) (lf 1417261)) (node (lf 134705007206549) (lf 130852219371546) (lf 134705007206549) (lf 134705007206549)) (lf 16712114361)) (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 16577511494) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008927827197329564) (lf 140753327095916) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70926620958785)) (node (node (lf 18143888187405) (lf 9372062967922403770396) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311917) (lf 8781713103371979554824) (lf 68723839311917) (lf 68723839311917)) (lf 1108016365720846534) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 9150593961442522431532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127007486189767) (lf 8191075022739054264334) (lf 127007486189767) (lf 127007486189767)) (lf 110621361578709332299202606) (lf 1080971123154092056))) (node (node (node (lf 13355835527) (lf 1144039658134208579) (lf 13355835527) (lf 13355835527)) (node (lf 15906218149) (lf 806232303625043980) (lf 15906218149) (lf 15906218149)) (node (lf 16711868569) (lf 129753110380576) (lf 16711868569) (lf 16711868569)) (lf 70926889361469)) (node (node (lf 2080579607) (lf 138552827412566) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 1071978769118249054) (lf 1466519) (lf 1466519)) (lf 123710025097375) (lf 9482770504547611443392)) (node (node (lf 103914386186389) (lf 7084360464600666636328) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 8191048000041778364428) (lf 139101174472877) (lf 139101174472877)) (lf 7584129097) (lf 3490133)) (node (node (lf 8265006124671624773784) (lf 9371954894725486215220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 876635) (lf 8781650056275731136526) (lf 876635) (lf 876635)) (lf 8657969261) (lf 878307491728326696))) (node (node (node (lf 106507) (lf 105563585773596) (lf 106507) (lf 106507)) (node (lf 16040452239) (lf 12013649934) (lf 16040452239) (lf 16040452239)) (node (lf 1117015867118911640) (lf 129753378816036) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9335178535360133824700)) (node (node (lf 101715631349909) (lf 136355548954736) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 9445372551661757775880) (lf 16711622837) (lf 16711622837)) (lf 15101321377) (lf 3162383)) (node (node (lf 8117288054694580748428) (lf 9298167911833444024360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575583) (lf 8781388846397831544844) (lf 12953575583) (lf 12953575583)) (lf 16846266603) (lf 3178861)) (node (node (lf 88255274414894044227608580) (lf 9372026958916594040896) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695943) (lf 8117306064141126238228) (lf 1695943) (lf 1695943)) (lf 2056439) (lf 878307492533633076))))) (node (node (node (node (node (lf 286725) (lf 1135014320561684532) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 8486529204579442917448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040714439) (lf 8117414150532183326740) (lf 16040714439) (lf 16040714439)) (lf 2056371)) (node (node (lf 1206988890263601156) (lf 138548935098396) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953444521) (lf 806234503185203220) (lf 12953444521) (lf 12953444521)) (node (lf 14967087323) (lf 9445624768634053771300) (lf 14967087323) (lf 14967087323)) (lf 141304358887647)) (node (node (lf 12416458905) (lf 139654889193596) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 81372987424776) (lf 16711622825) (lf 16711622825)) (lf 17248821469) (lf 3326223)) (node (node (lf 1302559) (lf 9298185926231953539112) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8781496932788888633356) (lf 12819226783) (lf 12819226783)) (lf 1925347) (lf 3162479))) (node (node (node (lf 1597587) (lf 1135014321366990912) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 9298240000213807661152) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 8117288053041151606810) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 113261375774854) (lf 102266661453876) (lf 113261375774854) (lf 113261375774854)) (node (lf 1466531) (lf 1112519960582537248) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 129755660517446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023743073)) (node (node (lf 1286173) (lf 9298167905236374257692) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 108860778528776) (lf 35738222026797) (lf 35738222026797)) (lf 134706081079461) (lf 3326245)) (node (node (lf 87421577519247) (lf 9297969755648862617644) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445602264933595545760) (lf 8781650055176219508748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1135037413930598572) (lf 13087604776))) (node (node (node (lf 1105927) (lf 1080987068958376032) (lf 1105927) (lf 1105927)) (node (lf 1417381) (lf 9372063014101892137072) (lf 1417381) (lf 1417381)) (node (lf 14430134423) (lf 8781650062872800903194) (lf 14430134423) (lf 14430134423)) (lf 16980599019)) (node (node (lf 99516339626131) (lf 139650862661696) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 16577708126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701911) (lf 9445723866517553774662) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002337)) (node (node (lf 51131384602653) (lf 9371954882630858309662) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187757) (lf 6936642381429482881036) (lf 106115557187757) (lf 106115557187757)) (lf 7584145509) (lf 3260743)) (node (node (lf 53328528793625) (lf 9371972904725949218860) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646665) (lf 108861181181966) (lf 1646665) (lf 1646665)) (lf 140203907735727) (lf 1116999920441557020))) (node (node (node (lf 9740061028098481635332) (lf 1135039060579942512) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 16577036300) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295834777) (lf 8191345248612301635616) (lf 14295834777) (lf 14295834777)) (lf 141304224653533)) (node (node (lf 10671546503) (lf 136354475212896) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 6051162634893771505672) (lf 2023591) (lf 2023591)) (lf 9371954918371161129118) (lf 3383707)) (node (node (lf 88521223348365) (lf 9297996775047603634216) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905906333) (lf 87970325725196) (lf 139100905906333) (lf 139100905906333)) (lf 8121098313) (lf 3277149)) (node (node (lf 1351843) (lf 9372062981116543303732) (lf 1351843) (lf 1351843)) (node (lf 1794243) (lf 8117261028144852451348) (lf 1794243) (lf 1794243)) (lf 1974511) (lf 1035935127954047016)))) (node (node (node (node (lf 155659) (lf 1008913531397734458) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 9150620998433449492552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714383) (lf 129752305074196) (lf 16040714383) (lf 16040714383)) (lf 9224480056518695862450)) (node (node (lf 10470137988) (lf 123155906297886) (lf 10470137988) (lf 10470137988)) (node (lf 16174653609) (lf 16577101844) (lf 16174653609) (lf 16174653609)) (node (lf 14967070931) (lf 9445723847825856102436) (lf 14967070931) (lf 14967070931)) (lf 9445881521099734106302)) (node (node (lf 32437673631771) (lf 8855148809891132719132) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091634) (lf 8781343808202534502408) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 141302345474209) (lf 3408153)) (node (node (lf 34636831121423) (lf 9298194933431208296488) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862567457) (lf 129751768203276) (lf 70922862567457) (lf 70922862567457)) (lf 13429788193594314408036) (lf 3309935))) (node (node (node (lf 872488965) (lf 1080973874818842696) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 9372081019704308629600) (lf 12416524425) (lf 12416524425)) (node (lf 1531287650685304852) (lf 8117414153830718210074) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1040503)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1062947929356861476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890977949) (lf 129757136912476) (lf 123709890977949) (lf 123709890977949)) (lf 70926889590881)) (node (node (lf 51129505521691) (lf 9150611967044938924060) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 130851011411976) (lf 33539064504349) (lf 33539064504349)) (lf 134155788370084) (lf 3359031)) (node (node (lf 122608365592731) (lf 9150449846254446313516) (lf 122608365592731) (lf 122608365592731)) (node (lf 1859779) (lf 81373390077966) (lf 1859779) (lf 1859779)) (lf 69826572574823) (lf 15033172035))) (node (node (node (lf 4764852231) (lf 1144037459110920203) (lf 4764852231) (lf 4764852231)) (node (lf 12684992677) (lf 1112492471180820488) (lf 12684992677) (lf 12684992677)) (node (lf 9076798001593970114710) (lf 7305649331493499338784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816731)) (node (node (lf 117110136283269) (lf 131954818023496) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515699) (lf 15973376110) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 8781650099156684619868) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224751841)) (node (node (lf 51131384569869) (lf 8264916056523206393896) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 8781316788803793485836) (lf 139100906021045) (lf 139100906021045)) (lf 8121098343) (lf 3195211)) (node (node (lf 10625756967207516225564) (lf 9372026947921477763116) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490512009) (lf 130851414065166) (lf 13490512009) (lf 13490512009)) (lf 9372026984762365821102) (lf 954870333990141982))) (node (node (node (lf 110512261111941) (lf 1144052856904466556) (lf 110512261111941) (lf 110512261111941)) (node (lf 1564847) (lf 1112511163147206668) (lf 1564847) (lf 1564847)) (node (lf 16711950489) (lf 8781713116566119088160) (lf 16711950489) (lf 16711950489)) (lf 139104664527037)) (node (node (lf 18143619751945) (lf 131956697071716) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639465) (lf 8117197971152999383048) (lf 3825639465) (lf 3825639465)) (lf 53332690051105) (lf 3326217)) (node (node (lf 121506840682637) (lf 9371810772940340330536) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401632412) (lf 8781370831999322030092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13282196226605658701896) (lf 3211615)) (node (node (lf 1351717) (lf 8855446067257749012544) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 87970862596116) (lf 1695823) (lf 1695823)) (lf 2105585) (lf 1144021519011135528)))) (node (node (node (node (lf 1106053) (lf 1144021520219095098) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 9298276015816687157320) (lf 15503532199) (lf 15503532199)) (node (lf 131956429406408) (lf 8191246162823429537812) (lf 131956429406408) (lf 131956429406408)) (lf 7852564533)) (node (node (lf 1171471) (lf 109962437656616) (lf 1171471) (lf 1171471)) (node (lf 131953073684648) (lf 12013748250) (lf 131953073684648) (lf 131953073684648)) (node (lf 16846119067) (lf 129754989428796) (lf 16846119067) (lf 16846119067)) (lf 2105473)) (node (node (lf 120407194837147) (lf 8486258964412544385052) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107355) (lf 90169080578056) (lf 12685107355) (lf 12685107355)) (lf 17248821409) (lf 3277083)) (node (node (lf 88521357615247) (lf 9298275998224501112872) (lf 88521357615247) (lf 88521357615247)) (node (lf 17248559295) (lf 8191246158425383026700) (lf 17248559295) (lf 17248559295)) (lf 13429788193594314358828) (lf 3187075))) (node (node (node (lf 2483134469) (lf 1117009268907638868) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124076) (lf 9298240002412830916708) (lf 128655344124076) (lf 128655344124076)) (node (lf 16443482325) (lf 120956614574106) (lf 16443482325) (lf 16443482325)) (lf 2023655)) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1112497972228702268) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218653) (lf 130856782774366) (lf 139103322218653) (lf 139103322218653)) (lf 70926889394241)) (node (node (lf 33537051025421) (lf 9150666010240467468316) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 8781641045777941495816) (lf 35738221977645) (lf 35738221977645)) (lf 7449927751) (lf 3309885)) (node (node (lf 8191075032088930599054) (lf 9298059827641410191404) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98530627489893313900199942) (lf 8191048001141289992206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 110621361578709332567834702) (lf 16644595832))) (node (node (node (lf 13355786375) (lf 1080989267981631588) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 1153019920025387016) (lf 15906349229) (lf 15906349229)) (node (lf 15101255833) (lf 108862389141536) (lf 15101255833) (lf 15101255833)) (lf 70926889607277)) (node (node (lf 7822230218758660702340) (lf 123159530176596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 17181892736) (lf 2023609) (lf 2023609)) (lf 123710025195735) (lf 141304224555201)) (node (node (lf 88521223397517) (lf 9371720700947792756776) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138589) (lf 84671790792716) (lf 106115557138589) (lf 106115557138589)) (lf 8121016361) (lf 3342667)) (node (node (lf 123705863954585) (lf 8412580087702768582708) (lf 123705863954585) (lf 123705863954585)) (node (lf 647179) (lf 9445624756539425865742) (lf 647179) (lf 647179)) (lf 7584211053) (lf 1144001175226966046))) (node (node (node (lf 7379454317793297612932) (lf 138548666662936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 1153019920293822476) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867253227672) (lf 108862657576996) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445872513900345131196)) (node (node (lf 10268893333) (lf 136354877866086) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 78074452492296) (lf 12953526453) (lf 12953526453)) (lf 15101321437) (lf 3260685)) (node (node (lf 121508719730837) (lf 9150485872852442087464) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 8117306059743079727116) (lf 8523341883) (lf 8523341883)) (lf 7449976939) (lf 3514795)) (node (node (lf 55528894341157) (lf 9298185939426093072448) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 9445453623052120358932) (lf 7449862223) (lf 7449862223)) (lf 2007267) (lf 1080971124496269356)))) (node (node (node (node (lf 1204359) (lf 1026927930309902400) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9371972933313251541088) (lf 1384489) (lf 1384489)) (node (lf 16107962568) (lf 8781650059574266019860) (lf 16107962568) (lf 16107962568)) (lf 16712114389)) (node (node (lf 9961593105864873598986) (lf 136350717116456) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 434227) (lf 990890335050367008) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 8707854098070271393852) (lf 53332555767837) (lf 53332555767837)) (lf 70927023841345)) (node (node (lf 981871590655615122) (lf 9150485866255372320796) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 103363220307976) (lf 16845856923) (lf 16845856923)) (lf 1876069) (lf 3211553)) (node (node (lf 122606352326807) (lf 7084360466799689891884) (lf 122606352326807) (lf 122606352326807)) (node (lf 17248559293) (lf 8707854071681992327180) (lf 17248559293) (lf 17248559293)) (lf 139104127590573) (lf 3539327))) (node (node (node (lf 11074084997) (lf 1026943867054456899) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 9150666050922397696102) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364884) (lf 140747824168986) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249018041)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 14765416540) (lf 134702859460757) (lf 134702859460757)) (node (lf 1135030266232520860) (lf 140753461313646) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926084087873)) (node (node (lf 33537319477269) (lf 9372080982320913285148) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 9445804897225986129928) (lf 68723839311901) (lf 68723839311901)) (lf 1108016365720846502) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 8486529189186280128556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466157489772093634) (lf 8707583856803861233678) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203907735787) (lf 1116999920173121560))) (node (node (node (lf 13355901063) (lf 1080990367493259366) (lf 13355901063) (lf 13355901063)) (node (lf 12684992653) (lf 1112477078286237708) (lf 12684992653) (lf 12684992653)) (node (lf 15101239497) (lf 130852622024736) (lf 15101239497) (lf 15101239497)) (lf 68726792364093)) (node (node (lf 5838675991) (lf 139652339056726) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 1153051258992459884) (lf 1564839) (lf 1564839)) (lf 140202833862815) (lf 9482761497348356702400)) (node (node (lf 121506572230805) (lf 8412526037910170271784) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 8781343810401557757964) (lf 139101174472861) (lf 139101174472861)) (lf 7584129065) (lf 3539285)) (node (node (lf 1008911880453079196) (lf 9150611980239078457396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175328519692063621130) (lf 9445732842930482954254) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16175194349) (lf 954870334661230632))) (node (node (node (lf 122891) (lf 123155772080156) (lf 122891) (lf 122891)) (node (lf 131403384938639) (lf 16577052686) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 130852890460196) (lf 1794139) (lf 1794139)) (lf 9445872510601273245884)) (node (node (lf 10805780629) (lf 138554572243056) (lf 10805780629) (lf 10805780629)) (node (lf 12953526441) (lf 5682263782215928414216) (lf 12953526441) (lf 12953526441)) (lf 17248821471) (lf 3211535)) (node (node (lf 8117414157133615939732) (lf 9371954888128416448552) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114341567) (lf 9445471633052583362572) (lf 17114341567) (lf 17114341567)) (lf 1941739) (lf 3195245)) (node (node (lf 99517413531813) (lf 9298276011418640646208) (lf 99517413531813) (lf 99517413531813)) (node (lf 1827023) (lf 8191093040436098662420) (lf 1827023) (lf 1827023)) (lf 2023651) (lf 1008913530995081268))))) (node (node (node (node (node (lf 548869) (lf 1144021519816441908) (lf 548869) (lf 548869)) (node (lf 8412526040113757855906) (lf 8855464086054305038408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165199) (lf 108861583835156) (lf 13893165199) (lf 13893165199)) (lf 1859795)) (node (node (lf 1206988891270258698) (lf 139648446742556) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16174669993) (lf 1112479277846396948) (lf 16174669993) (lf 16174669993)) (node (lf 14832853203) (lf 8191345250811324891172) (lf 14832853203) (lf 14832853203)) (lf 141304358887615)) (node (node (lf 12416393353) (lf 6641539521041959993372) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 6936669400828223897608) (lf 16711622809) (lf 16711622809)) (lf 15101304993) (lf 3195157)) (node (node (lf 18144022454287) (lf 9371972902526925963304) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 108861046964236) (lf 17114325167) (lf 17114325167)) (lf 2056427) (lf 3211631))) (node (node (node (lf 1597603) (lf 1144021520621748288) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 9372026976508780085344) (lf 12416524453) (lf 12416524453)) (node (lf 8043744303020015894674) (lf 90170288537626) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547861)) (node (node (lf 113261375897743) (lf 105565196386356) (lf 113261375897743) (lf 113261375897743)) (node (lf 1466515) (lf 846775147242684452) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 130855172161606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023743041)) (node (node (lf 18143888236565) (lf 9371954881531346681884) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738222026781) (lf 120955406614536) (lf 35738222026781) (lf 35738222026781)) (lf 134156258156770) (lf 3375413)) (node (node (lf 122606218076311) (lf 7084387488397454164012) (lf 122606218076311) (lf 122606218076311)) (node (lf 581699) (lf 9445732841830971326476) (lf 581699) (lf 581699)) (lf 1135039063399366828) (lf 13087637548))) (node (node (node (lf 1006706695) (lf 1117015865977405536) (lf 1006706695) (lf 1006706695)) (node (lf 1548461) (lf 9372081028500401651824) (lf 1548461) (lf 1548461)) (node (lf 14967038151) (lf 8781713113267584204826) (lf 14967038151) (lf 14967038151)) (lf 16980599003)) (node (node (lf 117110136283283) (lf 123158724870216) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 15839158380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690001951) (lf 9445795924111591833670) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002305)) (node (node (lf 33537050976269) (lf 8855464062964560855070) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 81373255860236) (lf 106115557187741) (lf 106115557187741)) (lf 8121016421) (lf 3293511)) (node (node (lf 53330676293663) (lf 9150620983040286703660) (lf 53330676293663) (lf 53330676293663)) (node (lf 4899528713) (lf 120955809267726) (lf 4899528713) (lf 4899528713)) (lf 9372026984762366017742) (lf 1135014318951071772))) (node (node (node (lf 9740205143286557491204) (lf 1144046259834699888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884109) (lf 1112497969007476748) (lf 130304812884109) (lf 130304812884109)) (node (lf 16711852185) (lf 8707854082677108604960) (lf 16711852185) (lf 16711852185)) (lf 141304224653501)) (node (node (lf 14429708439) (lf 138553498501216) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 6936606350433440595976) (lf 2023575) (lf 2023575)) (lf 9371954918370892693662) (lf 3178761)) (node (node (lf 103914654638229) (lf 8265006128515753967656) (lf 103914654638229) (lf 103914654638229)) (node (lf 7084401006900703232156) (lf 7305631306099873546252) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8121098281) (lf 3293533)) (node (node (lf 15235063971) (lf 8486403099391829803072) (lf 15235063971) (lf 15235063971)) (node (lf 1925315) (lf 8191048004439824875540) (lf 1925315) (lf 1925315)) (lf 17248952557) (lf 1080971124227833896)))) (node (node (node (node (lf 286739) (lf 1035935129162006586) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 9298194951023394340936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15101190345) (lf 130851816718356) (lf 15101190345) (lf 15101190345)) (lf 8389566565)) (node (node (lf 11543879812) (lf 125354929586206) (lf 11543879812) (lf 11543879812)) (node (lf 16174817453) (lf 1153057304226037780) (lf 16174817453) (lf 16174817453)) (node (lf 16846151899) (lf 108864268189756) (lf 16846151899) (lf 16846151899)) (lf 9445881521099733975230)) (node (node (lf 85232590831888008332066826) (lf 9297870667660967264284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 6051252706886319079432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2105569) (lf 3162395)) (node (node (lf 52229017165839) (lf 9371981909726180720680) (lf 52229017165839) (lf 52229017165839)) (node (lf 11806492703664705601592) (lf 130851279847436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13429734148749317144620) (lf 3342703))) (node (node (node (lf 1409359877) (lf 1117002671837872200) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 8855473108646722584676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832804051) (lf 8707709964190497603610) (lf 14832804051) (lf 14832804051)) (lf 974935)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 1153019921904435236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053766869) (lf 130856648556636) (lf 139103053766869) (lf 139103053766869)) (lf 70926889590849)) (node (node (lf 15944730714125) (lf 8855473069064303984668) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 140746616209416) (lf 68723570860085) (lf 68723570860085)) (lf 1099008066820260004) (lf 3391803)) (node (node (lf 122606218043535) (lf 9298023798844391161900) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 8707529813608332689422) (lf 1630279) (lf 1630279)) (lf 62129856897071) (lf 15302418532))) (node (node (node (lf 9597689991) (lf 1144037459110920259) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 12013600776) (lf 11611185293) (lf 11611185293)) (node (lf 14430150857) (lf 8117306070738196004896) (lf 14430150857) (lf 14430150857)) (lf 17114816699)) (node (node (lf 6641530511650192507012) (lf 136352864600136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 15972884590) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 8781713149551467921500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751809)) (node (node (lf 85837127663781805736280084) (lf 8412490009113151242280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 5903651734897633214476) (lf 139100906021037) (lf 139100906021037)) (lf 7584145481) (lf 3244363)) (node (node (lf 10625756967207516209176) (lf 9298276000423524368428) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1646729) (lf 140747018862606) (lf 1646729) (lf 1646729)) (lf 9372026984762097385646) (lf 1008893184392585246))) (node (node (node (lf 756688309476966532) (lf 94568200896536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433743) (lf 1062947927746248716) (lf 1433743) (lf 1433743)) (node (lf 16711753881) (lf 9445795903220870905888) (lf 16711753881) (lf 16711753881)) (lf 139104664395965)) (node (node (lf 10330428900450345598996) (lf 136354743648356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 8190984947447971807240) (lf 8120639541) (lf 8120639541)) (lf 70925010329633) (lf 3178765)) (node (node (lf 121508719763613) (lf 8412616109902717845544) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298010295745849426076) (lf 9445453618654073847820) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13282160192310947151912) (lf 3277151)) (node (node (lf 29140078370853) (lf 9150593972437638709312) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 8117288049742616723476) (lf 6375989319) (lf 6375989319)) (lf 111830139851395718072385586) (lf 878300894926897196)))) (node (node (node (node (lf 1204357) (lf 900827140743299136) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 8855464099248444571744) (lf 15503515811) (lf 15503515811)) (node (lf 15034073288) (lf 8191345242015231868948) (lf 15034073288) (lf 15034073288)) (lf 7852433461)) (node (node (lf 9961448981879698046982) (lf 123156577386536) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131954281660588) (lf 16577151002) (lf 131954281660588) (lf 131954281660588)) (node (lf 9224371956933029675162) (lf 130854501072956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023841401)) (node (node (lf 120409073885339) (lf 8855193845887406506012) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845873339) (lf 8117306057544056471560) (lf 16845873339) (lf 16845873339)) (lf 15504023779) (lf 3326235)) (node (node (lf 105014166282395) (lf 9372080988917983051816) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953559225) (lf 8781541968785162420236) (lf 12953559225) (lf 12953559225)) (lf 132507057873125) (lf 3219847))) (node (node (node (lf 2483200005) (lf 1135023667417153620) (lf 2483200005) (lf 2483200005)) (node (lf 128655344107682) (lf 9298276031209849946212) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832803989) (lf 122056126218266) (lf 14832803989) (lf 14832803989)) (lf 2023639)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1112519962461585468) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053717661) (lf 140752387571806) (lf 139103053717661) (lf 139103053717661)) (lf 70926621089889)) (node (node (lf 51129237069837) (lf 9372026939125384740892) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 9445723832432693313544) (lf 35738221977629) (lf 35738221977629)) (lf 131407143526599) (lf 3326269)) (node (node (lf 8191210140627843104918) (lf 8486511174787770613804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 6051252710184853962766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 110620845065368920025317422) (lf 16913031292))) (node (node (node (lf 10134610055) (lf 1117018065000661092) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 806229005090111500) (lf 15906218125) (lf 15906218125)) (node (lf 16711868617) (lf 120957017227296) (lf 16711868617) (lf 16711868617)) (lf 70926889492573)) (node (node (lf 7822230220957683957892) (lf 138552693194836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 1112510067527876678) (lf 1564851) (lf 1564851)) (lf 140202833862875) (lf 141303956250817)) (node (node (lf 103914654638235) (lf 8412499016312405999656) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472885) (lf 7305604284502109274124) (lf 139101174472885) (lf 139101174472885)) (lf 6912811049) (lf 3375445)) (node (node (lf 864779649745649816) (lf 8412724202890844700724) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 745539) (lf 8707854072781503954958) (lf 745539) (lf 745539)) (lf 70926084202605) (lf 1144021518340046878))) (node (node (node (lf 900812294652502150) (lf 139648178307096) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12819226767) (lf 1153057303689166860) (lf 12819226767) (lf 12819226767)) (node (lf 1117010369560772760) (lf 120957285662756) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445872513900345000124)) (node (node (lf 10805780631) (lf 138553901154406) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 8190993954647226564616) (lf 12416622761) (lf 12416622761)) (lf 123710025212065) (lf 3293453)) (node (node (lf 121508719730829) (lf 9298059825442386935848) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 8191093036038052151308) (lf 4228243487) (lf 4228243487)) (lf 16040960235) (lf 3178857)) (node (node (lf 88255274414894044227608610) (lf 9150666030031676768320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6375989263) (lf 6936714443421567451156) (lf 6375989263) (lf 6375989263)) (lf 2007251) (lf 1116999921515298860)))) (node (node (node (node (lf 1335431) (lf 1035935129564659776) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 9298194964217533874272) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 9445732846229017837588) (lf 5839167571) (lf 5839167571)) (lf 16712114357)) (node (node (lf 81605370723245044522893318) (lf 98967589650476) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 483379) (lf 1062947929088426016) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 8781641074365243818044) (lf 68725987057693) (lf 68725987057693)) (lf 70927023808625)) (node (node (lf 981886983952629915) (lf 8486511165991677591580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 7305757404690416893960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 59930162520101) (lf 3277089)) (node (node (lf 105014166282383) (lf 7379508371979579588652) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526433) (lf 8781641047976964751372) (lf 12953526433) (lf 12953526433)) (lf 1135039063399416036) (lf 3178881))) (node (node (node (lf 10000375941) (lf 1026943873429831776) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723173) (lf 9298240003512342544486) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 8191246166121964421146) (lf 1761367) (lf 1761367)) (lf 1153058410315284664)) (node (node (lf 46732801187861) (lf 131954281152576) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 16577691740) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135028616763703452) (lf 8191345269503022563398) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 116061638510497148659695712)) (node (node (lf 51129505521685) (lf 8486313008707584557086) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 78074720927756) (lf 33538661785629) (lf 33538661785629)) (lf 1108012517094375590) (lf 3162439)) (node (node (lf 1318945) (lf 8855464070661142249516) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 9445453619753585475598) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203907735783) (lf 1135014318682636312))) (node (node (node (lf 13356032135) (lf 1117019164512288870) (lf 13356032135) (lf 13356032135)) (node (lf 15906349229) (lf 806234502648332300) (lf 15906349229) (lf 15906349229)) (node (lf 16711950549) (lf 140748226822176) (lf 16711950549) (lf 16711950549)) (lf 139105067180253)) (node (node (lf 10671562903) (lf 125359358771296) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 5460866824533992112136) (lf 1564823) (lf 1564823)) (lf 9371954918371161194702) (lf 3318163)) (node (node (lf 103914386186381) (lf 9297969753449839362088) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 9445426597056309575692) (lf 103915996946589) (lf 103915996946589)) (lf 8121000009) (lf 3178845)) (node (node (lf 1008911880453079192) (lf 9298185932829023305780) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1695939) (lf 9445795893325266255886) (lf 1695939) (lf 1695939)) (lf 16175194349) (lf 963877533915988008))) (node (node (node (lf 221195) (lf 125354795368476) (lf 221195) (lf 221195)) (node (lf 131404458745999) (lf 1071955127135223822) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376104027) (lf 140748495257636) (lf 6376104027) (lf 6376104027)) (lf 2089087)) (node (node (lf 10268876937) (lf 139654083887216) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 5903624711100845686792) (lf 12953526425) (lf 12953526425)) (lf 15101321377) (lf 3244303)) (node (node (lf 8117414157133615939724) (lf 8486529186987256873000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 103363488743436) (lf 12819325103) (lf 12819325103)) (lf 16040943843) (lf 3260781)) (node (node (lf 125905692598437) (lf 9372062987713613070400) (lf 125905692598437) (lf 125905692598437)) (node (lf 1958095) (lf 9445471637450629873684) (lf 1958095) (lf 1958095)) (lf 2023603) (lf 1026927929504596020))))))
set_option maxRecDepth 524288 in
private def p25824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3492697c6351a5d344e31a8d1287870ea41e143bd87520ef266ac3a919a91a2e319868a8d2718cc349468d8c661a32213c3ab084d1a463198690858b0a84162453f8c6a14fa66dc63519b5150e31a85428a7718d429d4cd78c6a335a29ec6350a79150631a8540877f0ea41df444d8c6e113213ec40d04f917fe2ff8d768d971b2c69c4d2384a2348a6f7c26f032a029c1f1896c8f17016c203879a8f1316e426887890edf1e2c3b74d4b80f604bc0558d4b011137b6122896c9bd709141044de9880a0faa243c489090d379e1168225032e064c1744de5880634fa6f1c3e1097509ce13982e88f1b1dc43c64de1848a09bc0f2823112da0f8c2c3831f014d377e34085b89bbb10346af4ddb8c9208da6ecc07d0dd21bf4033809901d606140ec4dd180a237426ebc16d1bab09240484dd383b2078403781a3033a0e7c6e8c05305d1373e01c808c8ddb1ce4376407982b219f203bc077002a01e26e6c58304e208ca6e5c5090835372632e84a6841f01246b74207841e0064103427d80b209f40524721834a0ba2243c4870c191c463cb87108dc31b843904d9d8b0a3672610cc2116c62d4c0968b829843308409481431859308662981371841371e37486f18f2e1bc26e2c3ab07d5370e6488657193133761518cdc984b206c41386a110452d6600e80a2969f193434749978cba16424cac99512f61a844cb431f85460e0418f412b969e0504095814516b12d3e612814d02722d3a612cb69026a30926e0c45709bd36fe30085810a7e174245cc8c511721a844604dbd89e2129a6ddc2a3063d36e62c3860c9b6f040c0ef4db583ca08da6d9c583046936be00a8dae9b1313cc6c44db1803e08226d7c01f04091a26344860c9b5b22fc20988b68e0f1ba43cb87068e131e4c3844dab875a16141f54da98b0a1832387c70f0f2a1c6a6aac4851aa9369e28284bc9b4b16042bf860c8eb3082c15b82e88dcb1b943ac4d7d833235f26d1c50b082d368601283ea9b3f124408f4d9d83d608e26b4c5011ad1366e2fa86010cf536360208d8c9b330eb43064d9783ca08c24b2c1e50409257e4b2832312bd365627584a69a9f0adc06a43d587aa0f446a74d93802e0482127c24f1a2936460278ce08df31ce437c4d8f803e02926c6c24f01251c7e3c5871e8ec31e5c3b04d8b8b0617326c4c4370975361e2c183ea9b0b09ec2c1896c9b07188c33a4d81815e19f26bfc583047135f6248811c9af700b40424d798c6e18cc26f4d7785b2182429e4d758c6618f41764d7382de07826b8c39f03bd35be01680689adb0c5408f4d6b825235740558d4a8e2b1e2c38a4d698d0a13926b3c63d08f135966b080849ac71974121814d0b22338c043476789ce1d9a6b0cce30b21357e13d80a49abb01ec019813b01051e060cd819f05d11b26019808919c6163a273c7710f01138e27383e109c5170e1f183e909c1135e32686330d92135c34545bd8b8616f41f542b18c660e0c158468f8c661a3a064c2a101920be41624d5b8bc2106a37dc6fb0f2a1b9a6acc0fd03c1355e16982cf0379355627b84bc8eab1d541ee46eb8f261baa3bec7970ef90c3e30e863e853f0a7c086830e9aa70b4c16781b28c7f18c4182863e9aa3120c0c8810e9a9f02ac0874d4d8ce212f26a5c10f19ce1bba6a4c7430f261bfa6a3c0ff00e10abe05e82ae9a8b04dc5f14215842a14fa6a1cbed168e04a45f14d418c6218fa696c6311a5934fe22384e09a7b10bc3064d3b8c42166c3394d398c620c146964d37870e172a0dcc62103711cae0a58b588dc71b8c39542af853a0aba69ac6330c861a2a165c635059534ce310867685bf189416f42c985420b22698c6430ce90b7e15082f5058906e62cd8674836b06d416f81b897c318842cd85270f231804339472d97c204dc60247278a0612ea386c50309711c2e318861f05f618fa372c7990e1917be37287910bdd0bb616882cf0d1a180429e42cb8a2e14fa158c64f0d1d087e176829d0442087c39382b081df03bc165872d0e1534be10c85c10a8134b630c863e9a5718141744d2982662d52693c2a30c66193c30642c385420b0a163c2a1058d0c3614f830c9a4b190c3464d238afa25b2690c50701fa05a40f0496d83ca08ca33ec48b02390b0615082c08cf319f42f986788a6318d410b851b0a7914ae29585f50a6125ae4b689670d4225aa68fc9f3144e1ae45154d1d859e0b741174d1b93ee290c34e8a449a33066468bc0af0239189e313852682cb059401f808c872b0e841ca82e88ef3111c1df46df8dbe1de2132c2651a2b010404743c187520f02689c2150a8133f61e38cfc8dc31b843a44d1184e2172a687c6f50ecb1e2c3b24d0d8a4208840fc4d0b806208840344d098afa0faa683c2570b4134162f5841a8e471dc43914d038bba15dc2d04d0189220faa042c07b010933fe00c8cf699fb01240344cfb803233e612b808e813701f404d4cf78492023a3cdc26f01491cfe3ca873e8e4f0b2c393872d8f361cb267ac22900e533ce07681ca99e3013404d4cef8bba33b61ff84188d8b0e2432186c499d71bbc674c7950df5339e3ca870e99cb1c443cb86fc99c71e043b886f699c310040524cdf87c6105a362c63309ba1b143474cdd8706193c18f4cdb8432150a66cccd9147a15744c54cd98a8a152c4c84cd7842a14f266ac05d0785) (q (ReplayFast.packedGroup 6 0x1c6c3788ce91e3a020a795c03919f13ca620084169e4f1a042684f2582ee3c8e12e80909e43005c046478f8df21e3a6b0c303045d08966b08088833b13fc08183cf00ee107414881df0346067411243b5809a0ed26e9c1850346067404f822504d2374c0e882929e3f15f411b40fb81f60e7c0f042b5856a033a78ec00101313c6e0908f19804608da78bc0330292020a78ac04907693c4e0578f11862a0482787c70b040917062e08f0d843214f2322c6450c8e0faa785c015003e083213fc27f1e13067c0534f0782da12ea767c0350a423b3a782c5831bd93c0e285841a9e030de46dd4eff80b6101c05242af8c220bc419c82ae9dfb315c32b8c5a9df701541df845500e116f62de868c863f044c18f4ef99df225d44b8854712dd3be677c85610aaa281277cca0d0a96282277bc5770b453bd6321868e9b2b11fc6ca4ec380fa06442418ec301313bce242840907d53bc601a82410109378600080828e9f0e9c3a7456f8ade1b7c3a347758eea3782777c3890d253b462828ed09ddb15cc32985a28b870f8c2e184df07121a32755ceab1a2d3bae0ac8ee9891612ea773c3e90975397e0178e5e9dcb10bc21a857a9dc700b4770c14301053b7e0b68e5881ef041407b82e89dbb38243734d1982a63462727c5a70b4219147274edb8746078276cc3a305353b5e0c284e49dab061c04c47258e4a1e0a3a7cdf50aea1d3a769c0491c5700b47154ed18cca12e2767c58f19c60212766c4810e9918ae315860c9d970fdc0c7809c9d9333a475c4ec7892206ea762c5770b993b0e38287549c87160c7214ec1815a0ba275fc6491b753af610e8294835f06bc0514ebb8a2e183274ec48f1d391d4e27387529d7301341f980988e9f1d0c3a74d8988960efa0b9c48502e6362275bc7730e0a39ba75ac4cf087e0efa759c05507520f343414eb1807233da757c4bd0976188c322860c9d5b02ac74143838c9e0e0c3464eab87020482754c05f0a7a0ef2753c18f09da39da751c049005e0f1c7514ea58eca0f72751ce5f1d431b9c39f8df49d3f129473787050ed13a762c383ea9d3700bc0238e5f0dd21b9c3888ce907a93a660c38d7685530194154821d04093a5e27984b8809f013c3cd40f9820e03e41744e958de23572749c3f50e9509ce051827301493a4617c82c49d1f044c11c4e8d886615ea745c48509e612ea139c38504e5129627684a49d13057405781209d0f1ba43788dbe9d0b0b3c0db4e8383123a06241810e9c5704ec7158e5e9a9f04046a74e7f80ae0164174472183521c8273ec46b01a1381e24081871c0e043a73dc01f041539e608080f505d138e61d48e389cef39bc73ac1cb1ce71c7c3804d4b82ba352a738c05f05d139be1fb8e6e87ab061c1ea80989cdf063c04c44418882109a736c04d07e6061c0948e6b813233ac0414e6983ca37aa733c66b087612fa732c5771a01398e1108cfc9cc3011c0334e5f81da019a72ec3b71a920262251c4eb0945396e12b80929cb309840484e5784d608ca72ac3f703220272315c0cf0c560342729c649063d394621b80d287670fc429a83b28af715ec727c5790c190b2631482c89c9b02ac09787389c9707ac2964e49840a082429282c49c8f17a433285a29c8b0edc13485330b95390e13d82389c83125418e81209c7f0fdc6b44e3d84961682714c3f71c5138ee05884269c7315dc6f44e37876e03666a48cf081a7036400b80d2891312242458dba9c6b371c6b74e338afa092c1194e2d8a4a148c7164e3189261832717c27b1a453716335865f090e37143064e2d890e12f425d865f1a7938ae6e380829c3315dc12d8e189c53064404c4e278dde0222712c6dd0db6388e32186929c430e0c32786929beb0fc46fa4e1f8a2e14f270ec3e30b41386e051805705d138662ef85a09c2f1c541ee44a588fe129270ac6f90105384e37780829c2319241c983a31b76056433b4e0f86fe36ea706c7410de2020a705c73f0dcd1946328831e81cb038407280289c1333a404c4e078e2a1c0404c4e0584923732680c4091a01380e22383bc9c03156c2ae80689bff09b4174479d84de029a0f1c1e300511cce399879c9bfb052401980889bf70f6c2534df982a6352a39ec4910e7937de6738481021e00443a54df58a6a0eda6f9c5b71be31e343a34def8a6619fc2da4dbf805a020a3bcc4830ef135de02380989ad703cc07d82e89ad3011c04d4d5f87c608ca6a8c40700b6357a6a5c0af01a134fe0c8873900120262112c225045a0ba23d0c40700b6028a3ccc0470dde33a404d479588061e523cbc75b08551e562428d3e8f2717ec6df478580fe35aa364c07b0d911de60198d4a8eeb09146f7473d881235a239cc07f1aa10bb631982ec8d07100c3bc462d8c5a1a0a1dcc3a70771044603f811087670e9c1d943b7874e0eda087c07f021d027603e809c855b0a74156409780fa025a04fc07d013d026603e8098876b0e9c1da408380f6020a043c07b010d022603d80888e671cf439947378e721cda392c7390e491c5e39c87168e0b1ce4382474d8f2e1d323adc7750eb51c663ba87188e5f1e6439747718ee21e8239ac7710e691d0e3c987428e971e543a5476b8f2a1e123a8c7950ed50f763a883dc8e9f1d3c1ee474d8e9a0f723a9c75307b91d2e3a583dc99e30fcc03e8cf0842b18d410a4d258c66) (ReplayFast.packedGroup 6 0x13c4083871d031e32cc18d84f9033a0ede2b5889686373504236861b11be158c44b419d878a32e40ce8ca50a6a22742b188f511de074e28b853a833b0fec02a83bf08aa2392036c31b18b601b40ce81d302062caa0e9c3c5078e32941fd8511082d067603683c5076e32b42f28cb90bda32ec18d8c5b05220a3414381d3033a2cac1e38ca51dfe14447b68bcb03be32cc1fc81851f6a11fc34084d103af1dcc3828098833b01b41e285e5051a0a1c0eb806d078a0edc65685e5197217b465d831b18b60a341438ac7159232946898535033a14446598cdf1f6a1a0411a82b11441075e1fd8fb683a701146708bcb008e01345958ca500e20fec1e080191ade335a036c5e50636316c14682870e8a2f2c0eb8b2b020601b4022804d194a0fec1e58e9a80db0c6c62d829100da14440f0406d876e32b414681d7165600e45c6822918f600d42f28cb90bda32ec18d8c5b024a01b40b38c950cf2196c11e8089136a1bbc1e5873f1bea3292036c1d716560c6c62d8291158e2b246db806d1bce30e2036c31b18b60a442f683b703ae2cac6db81d3030a303409285e519721d145e583f9195a32ec1468287158e2b2424080ab00da043c38a87110e021db46e98cb31f6a3c9a036c01900da36dc0e98cdf0465075e3a28bcb076e32b42f28cb90636316c148828d043a011c0eb8b8d011e3454048802b007e31ec092816b02aa303464a8c3901560aac240870701d614440ef8185021e1c4c3a18df5194a267e1fd8f848e0f01ac38380c083af011c10e802d03ae01a437486f11e2e03f46064745876e32b42f28cb90bda32ec18d8c5b050e10046708eff014e06840228ca5030a32cc6fa83f11f6a11fc34087450ede13420ebc02d07f2011c03489a50dd206143788f8b03ad0ede2f28cb90636316c148828d050e08747b1850b171a268c4cf8b2b005a0edc0ef81851f76329477f8bcb07f226927ddc02d1d410ede595802d043a03ac7c98ca507e214d402483b71c17382c035499f820608a463d822d1ec62e3428581e11ae605a464a82c1181a08f415583cf133d268e7b18b8d0a1632e41e28da307f6329468983c70a6a2cac114822d0206348463d8d73181a3254160823d0556268a45ec231115b008c09048a38902061c088431b85220a34143821d0ba617b42f28cbb19720c6c6528d130a6a22f44518fb9165608a463d852b11d607d4456870b11ea1aec2af88e10826232a7dccea1005600b40478b8c807300e4047431b87f60c6c59583cb1f6f015474dc3c119ae14c46b7c51904650c6e65c8eff17960fe41fd821d008e3edc6b78b8d011e024400b802b007e04944d28fa5181a3a6c0c28cb31872124418d81229f6f011c65c83f907f632ec1e28f6d196639bc2778681031e134e38187010f1a1dbc26884d307b610fc2da8533077935be65c83f9005a26940c38c39030a35bc3738ce91cde32cc248831b1b5b048c01182308637124465d831506363254272838d1b593a8602483c71d4233f27dac4eb0bda32ea6b9c39b1ae5064e004810e816702cc0c9811c9f670bdc1604fb1857608127d7c24d12d93eb668780869f571494291860c9f5318e438585710ada087428e82068f13028c052818504d21e227d3c65d0aea08927d2c18f134906360c68d769f470c5411a4da1892a0c646d043b587e60ed26dbc5111b6d3e861288db49c8b0134674873f1c8a026a6afc26f011e005400c8d5f01493e0e13380909edb13e47b64efb879e00e41fd8efb1f053e7e240812d021d3e760a284ed08fe37227cdc03904a6023a7ccc14101113ad623f875119d213b4737818f008a3ad21dac73f19d201341da8099087e3cca7cbc50308293e560f28315046d3e4e1fd85031f093e4602483b69f1f13d420b4f8d87da105a7c5c12501053e2607b81de9f0f143c20e4f858792105a7c1c3cb082d38562538e150ed13e0607581e09eff181c2fa843c9efb02d42134f7b802a1a0a738c05d1ce13ba60b08ee89ef334fc3774f7787f60ff42264f75826a34fa238c3c908e13dce0f2820c88e3111c2384de9875237a27b8c05b080e0efa7b7c2ff074936866d081209cf7005473d4f6d87fa105a7b5c04301aa008c1054f6987e60ed239cc0ab0e713d9e0c88d769ecb08f40444f6382da02427b0c4b10c4619ca7afc4dd1ebb0e243484a0d978214845e549a9807a007c0298055059608224baca0d12ea15344b849a784b63bda4d2c0471dba01a24cec16f06d9266e4cd89af134a0c8c4d4499b9336269c197899c93370ca419c899a9eb7037c0de4f598cd213027abc5271eab09442964d3f99ce33a41fb8d3e9ea7011c0268aea81c7038c0144f5183ca00f41054097808e025a7a7c385070235fa7a6c435090d3cde02683f3013d282679b8a08925f15544974a0d8ace15445064f4b8a9e15942b4898a9e930fa41f08f478c6a18cc2e34f4587d2024c7a1c019046d3d0609a80869e7f010c06740ad815a033a79ec52115513cee67287389e73010c06980d105423b0279bcf371e7215a42ad89829e733cdc4c8856314653cde2b2856b0abe2602504cf371412281c2b08a10941315742b38a089e6f25cc4ba855912dd3cd61ff85e1082938260238e090ddd3cce0c284e09e63016c3414f2f826e12040874f2d809a0eda78ec1271d350c6e18d831d0d191c760a181cb0e3a))) (q (q (ReplayFast.packedGroup 6 0x1ec6b148a3825a228a238c4f908e13d2e0168f989e83090c7a049759e9625d27cac2551fd53cb61f98f2c9f1709347ca427f881a09fa220c48d08811cf60cc873c86af0d5c7c54fa18afa3e8280dc3e30b45406648188c50d5e241280bc39b0535405602a83cb19e9404e06f81baa0230ff4682500f87fa13fc682500d8916056425e500b8bd6168a804c5dd1ded133e23f84cea00f0fec1e58fc68ca30ea432845b18b6213422d5c5ab013540160c290038a2203f40ec500189d63c9a7ffc3c907f610620f1c04303c53ff634785cc9ff70e640f04ff98c52149a7fbc3cb1a8d1a0e1d486829ef709c47d14d379a6e171a1c9c03d1ef5065e0cb839303b9335e28b8cd69f6313dc25d4d6b80863ec20f1c2bb03c635ac79f4ff581da03026c0c15d1b013fce28484149d2f121474b4ff18916058c25f4fed83323fb27f7c247062209b41184fed8922055c08e4feb8afa0c4411a4fe98bba15dc2e54fe789ea106a67ac03d19e93f962f28fbc9fc70ff47cb4fe187f60efa7efc5cf09a13f762008d049bb3011c6ec40c3818600a27edc4ab07d53f662be85a09faf011c7374fd588fe129a6ccc3ab1b313ab60938eac9c0739143734def8806111c7018def09c53af61348ebc99db17946764fd3874e11fc1f7874a9fa3172c2e483890b0213743474fcf878e1d3a68cc4911a313f3623f84a89f9715f41194fc987ee3ad27e3c5eb083119461fd8d088233046432841d7831e0fdc276847f03ad3f1622384729f870f147b64fc187ee02627dfc3fd08353ef6288841c9d2711fc7494fbb878e37d273bc5750baa163a3c9c18f1ced1cce3c98dba8e070ff4381462d8806102429d45cf86ea190418687330c5917262e783e30b913ee6057811a83c70ea402f81e29f6f145420d4f0588921382610c2711e0904ae0958c20858b10dc1624fb5886e12e27d4c51108353e2e17a8f818c4a0b0a7bdc22904113d9e1c386909c1338246df4e87805a011c7438068934f177c4d34f51878e0ed2798c37b07493c4e17d82c49dbb0bec30f82c29c8b0fcc7224e9b8bca3c0a731c5e91be7199c2d14deb8dd601926f3c6710b4535360b78d4c9ba70f2420e4db18006043a6b7c43708e5351e01d8d469adb19fc21f84de9abf186c31f41d783ae133a68ac7050ee52b262458f10940719bc30648cf890a0ff446749eb8252020a4f3c48b02c635b24dac5031e5126a60ad8f12919f13d427248b787ee3d9a131c04104c5225e129809284c7098c0494777827e33ca381c4ff082d1b4e36981e08ddb0be416045d18b0617422ddc4031c0516e60268df48adb0f9c01444d78492357a0c5c3a91e61012e025818b0131134e07f8076833b3b74033406d84760a4a035c5bb13d601ac20884e90ada067459585e5197217b465d85d3008e01b41e38ca50a223db462d84d3196501b60ce8b2b008e179465c83f90b760a24141826900d610442b685ed197601b43d588b7112a026c11086fd0e061bfc63d86f10f1a1bac3a1824f1bea2e34652802d1192019c2dc857301060fac0e484d718b6234c27f8681196516e644a8cbb0ba616dc2dc85550d02233c4d48cb28b7701ac208856d033a2cac2f28cb90bda32ec03685d30dda16ec1478777194a232411982310b0e0de434688d30d0213e4659477799720ebc29a8fb91196088429d8c7b0a3237b2376c4e9078e329477f85111eda2f2c62d8cb3008e134a2ddc2930eee2252035c56d033a2cac2f28cb90bda32ec0368897136a32941e383f10a6a012438e87410e8e1d24378878d0dda01ac2e982691a5e16ec4f386a9140527ae1378bca936b0fec2b6841689a70fe40c7868109a639ba4d4c3a91ef63c3a44bc56d0bca17b42e9806d033a2cac144828f112d22a600a8db0912f337c65c89a9194a0f1c29a871d112e1d1c31c86df0ae23ea445449a999be0fec11988c9803e14c41e04897878e37b4119852b0a623be22b6c19d1656179465c85ed1976174c1e284130ada0f2465283f10a6a1c743a387490f1a1bb446488970b6a15cc6f68c7b134700c4731489780da17942f68cbb082615b41e48cb9194a14d435088970ac223840e988de80d70a4c11d8249048a091c5c68c7b192a00b404482211f3201ac0928f8118b523262e98269051234bc2dd87458d421a8c4f5456d8bca32e42b685350e8922a61108c7a8eef08841228c7a8adb0f140ce8b2b0bca32e42e9856d171a093c63d82210ae21ddc39f87450e3b0fc47c8456d878a067459585e5197215b45e583f90e3a09a46b486ff0e863e443a2c3c919491c760ce8b2b0ada2f2c1e285e50bda174c1e48cb907f200b46528f911d421d1c11086df18f609146f68fa90b0a14ec47a456d878a067459585e5197201b42e9826f19c23bfc00a801f008a32946fa87470dbe15c42b682210a3a37ac63d470787e237cc7c8419d833a179465c806d158e2b24137826d04d62f2c38380f900ed1c1e1fc8269078a0f2c652804d1bea11563a48705013506760368eb1171a06741e78076876f00f4734431b87f60f2c02a83c0833b17942f6806d033a0f3c08388950636233c2b085551192232c295803d048a26a4039431b912a1c2c6a088a90c3623247a881f318f506760ce8cad078a32ec08181070a063db462d8cb309de0c6c1db88e4833b03ac65c8d9117960fe465d810318b6) (ReplayFast.packedGroup 6 0x3ed601e90fc9e8b1c443b684d0985b0fd47a2494f937a253c2aa89c08af3168c2d385790a592f960978c2c954309bc85e450d874614340f0472d8e5a04d40a68be4953f2a7c55082e89a5704ec0a181411809280e3c685b48d9309042ba85d50d9119a63348fb48cc7198c5014c9d848e08ca583c5fb1a552c0e1f08de31b0612f2508c9751422282c2aa897295fb2bf4583812f160530be6178135029a310a617cc2f026e327272fc0471cbd44a61e4849101de1a0c0d68e70a24f3b1c09051258a663442891c26d044544860cc84ff03b9447e1fc819c8447089c11182e8a23b10dc7ac4727886e1c9a6acc1671ab1446e11484d2a23340c42d04fe180aa0f2c7f051038bd60f3628183cca16f144468248bd862a22f26d4c31502452676245816f062a267409086630cde008c05a8da9046d40c62be91029bb714441e6c3cf083901d602a83cd00ea18fc23d42f39bb640c2108c3fd09ea42da06dc2f3008e35a404c821101b5445e1e78fc68c57059c31551158496168a889c25f0b4e19b47274fb1890a05a47d8511182ce443e1cd81e0a21b196c6ca4fc589f63f12885c3e9097d44261468377850e08ca077c4f91bc9036e06d837701dd441e2f58e3ca20b0fdc0ce5103862a168c33690208c570e6c6ac40df83d6037c3154f9f830e3e7a7cac26d1f29440624889a89d7b3af46b44f2787f2120c0c88f26a1130a9c84450ff879e33d268bc15b1a2d0e461c88dd0a1fb0a841528204a1f717b47c350f984da0e4414944d3879e134a688c5831a2143de1e78f6c852b09bc14a4ac982c62b2287ac5ed1b9543ce67885af1e5943b61fd90eca1e305040a18b20a1cb091c87248ad862a3e8c11883e9115941be281841a8eb3010c837801f00ae1d62877c4f9083943b61e48f96a1d713a420e50838542420a874c2711afd1a163428d8b84e2362a7d3c04305763e9c6b5802303ce189c06b50e78e7e1bba872c9a907d23e8a871c659071a0d0a870c67f11721a8c35488e4a1bf0e8c2f68296a1bb17947d450db8cb241ca159c259056543662b9826f1bd9068613781a0a1af1dd41cd826f0525435650d8a370d7627d2869c3f70e95434632b90729d831c2c1054dcd848e3732038c01f00e1078e0b381e3044e088c7604071803201c270bc07b0906385c72650cf84d2416a866c6030ce5432e1a68236876f08a41db50c98a0e040c6b9426b844609ac1494d598a223562863c5750bae1632862c50b09790676023819ca1871794860c3ff1f513a6e1ff8e9aa17f0f8420c50bd848e0a4a7c0c0fd02d210dc7c09092852b091414a50bb8bae3e9285cc245046d42de24283b4a167175c2ba90b2a16b13fc7df50b38cb2051c11250738bae41ca84ec39b213942c60a38088a15f0e6c12c8d6904d20a4a7d3c2591f4d42b631886330db5367e0cc8157062a367a853d0a703c142ae7388682a15309c484e50a781be0772852c4651ae5427e2f6909ea14706147c450a1a066048a84fc51508393e960a68fa4a13b091c14b509b87be106a080c101087211ea69ec4351a7942662848f34a12f050c6dec6571b793ed6245816309793cfe15d8f3e9b73140c7da4d9d847236746dc4fd589da3f5284ac17509813d660ba8f58a127141c21b84c0a123007400a80d483b703f428381690982076c1ab80d2a11f052432b8224a11b01240334d4f8086353a845c3ad03ce00a2844c2a101a9421e07f843708f542162c38232a1070bd4174508187ea410215fc439057e035283fc2b701a51cce66e8732a0fb197409c84a68d8f1b1c692507b8c6211e27c0cf8101a526864d08fb3129d3a4e2ba8e92a0f315d41f8874aa0ef15d41f8874ca0eb0df434840b1886202c422050738aea16422e8c40d0c6618d413d85d0a0e30d7c105506f85420a9410541718ae61642045c171011541b62b088faa0d723ec2aa88f2a0d30a8415285f90c12149c105506782b60482832c0df05d1418e0f2824d1ad541860ba84ba9b0b09346c2505f83ca25b410282090b0a3fe27b9c24d1ee54126203904896b3102c0d58b5902451cde39b8782a0bb1d7c7ce505b83ca0c5482cc24d04613d1603f84831c2e3ab26c9c253062a057c7a28d9301253cfe057815b1e7d410603f904086db0c541b65057870206da82acf4d097619bc2434f4d897a3d34260505382820732744c48b1d114146278904f871a07320d7c057035d41361f485a284e70164139504b84ee029a824c6350c6e016c1e15047a08e05340a48beaa08f314c0a38bee95fb04d40a38afca08b097c33885a69c7b15f471e504384be379a252c14309494106241874a9e17081c785828701490ace11382b2a07f120c0c48110a07b15f4137823486df0a84151836ea0770a9c1518120a073122c4d4503782b206545ac867ca06b179c2878414a06712547185031846e383c1194f7380860aec7b941a188160684053502f8a6a1c1a816c01b004e0812159c2b3040d386e2f986010a591e063c08e1aa05718dc07382e8a053199c77a502785ea3cc2812c295052e0bf411750238b4214b431085a2a04315f411b8fa11c95377e1fa8ddea03f14d480ec5d90d0229027f5c5d90d0223fa027c401009d3e9e15d82069f4b090c7d34ec387ee3b0a1eac12707a9381e0968e069bef01fc6fb4f9987ee3e92767c2411d9d38461cd8e109ac7)) (q (ReplayFast.packedGroup 6 0x28cc8e88a3091ab43c4588449f8942127c46a496f92de26242a4897292df152c2b18a0a8a9f25c42a785510ad228122a7c97112de153c4bf49718a8a15742ad897091af221446b849d11cd41b683688ec81971d3c59240c38196030a882c3b50dcd365632b8d949e6701f4674874b013211f47994fe988023c0a675c18f220918366758e6e8a4b15f41288fa103ca16842d185250a460bcc3248d990c1a124c1f5427d8aee09f413c8fe90596029c2e686c50b3d38de02683f31c6d36ce1388db2a3af192c34542358bce374a0fdc5dd082907de2be8234800b07ec00281f6a3ab143c4cf403f807e33da8e9c48100fe3f3a303c6070c02125a8e4c5ed239147462a88982a39b0ea48e651cfa39e47444c08547131147462b08555145d473e2b3854d0ab225fa8e5d1cb18b547361fd83eaa397148462551c989fa3efa7d8c4371f613e1627c83fd1f09471e1108e869c1b00b47068f2ca38b17342e382190a7d470e21f81d787ee050c0eb51c19f921bbc771505d88fe41e482e4ce59c9a339445b51bf892237926d4c1851b5146f61e38ed2a3770ff420a51b988023e5a21ac4351d2d46de01181229ef345ec09b8f78a36b0ac46bf42c585f60b128d9c2a105ee0ba2711c3871c4536760fe8edc9a370c746ce4a4793f2346c52389faa363050c09d8c0493f319fc4fc49f58d4627d28d7c3ff230d43e612390f884d7091413541018c76040215fc043057d076e21b81daa35b13dc8d6516982d645a2755c0af1d552a4609d8a90861b0dd41864fe787fa3f9a85cc1e521713dee2c18f7a8f130fd43c4474f87e21d3a757c3e91d5d36468498d909e6b192c1f54eb59ba616fc26f4e0b8a1e3cd26b7c5031add37860188e0a83af3ad40eb86ef1bc146b62428f069c6f17342e382690a6638da8d5cceb1dc546a61fb807d19d21d2c0058e6e84ff09f413f8780a0f30e9c83c418b8792062a8d3c13707f2061c6fb86ef1dc200040018e06a34b346461445a585e616926adc3ff1ab5468e2e38d37169d45fe12085d70aea45fa8d0c30b1f4104662008ddd0b0609ec00f802107d6029c08c8d7ea33f0794179519d8a06105a81bc401206d3dee1238f7a9b6b09346da5071829a3d926f8c5b91be216de2ea85350aea0fc42db4347868e08da104d0710411466e2e283870d1946661c28f5aa32f007c00c8072a32b0dfc11b4a49948e346c4feca47149127e64fe8d1b148e27e24fec69f0d4e1a644fe4a498d662922523c6b90d46291a4fcc69f0d2e27e2523c6af148d27d634b86a113e1275621083419eee105a19dcb87009a2cfa19ac33b13ea0cd44ef433b86760d044ea519380d646462908b70a127040c1e780770a220a1c20e4e61827e3a9a06dc06901b639827aec05f22b53a5674a86fc9d3f13bc340888d1eba23a23b4c4370a060576245815d0975129625281431d3e1da400086f91dc10c6624a83189b4f19946d343579a4205a472883572125463e12b8ef6a31b386c2cf506189ea41827c7c3fd1f1d01e60cc8078a31717946fd518983561392342c4090d09461e2ee841a9bf713e47df451b805a022210bc2170a3614fa49bc0870dee1bd427387651bf6164a490c937126a1a844905185a30a461c4f786a71455461e35286bd13fd461635c86b70d3e27ca8c1c043057608325a9cb83168a04cc5a948c38d2e230a8c0d0e111d145fe32b8d64a2fb100487a4641814a0e14051430d8c820c328bdc137010545e628191778802106a7e0c0471f8145d615282a3048a08c28b9c05b080e0f02728c16901fa39428b8c711021d459e24882a3054e459a8b7c16b1f0545b60ac9080a2d715dc779516985460a8412e839b06cd459e0cc81229c870a941518e429e3f457c0d948b3854a0a8c78f415f82be3b1a453c8a711660cbc4614a7fa1d229fa1cec39d0cf5459612e817ca1d30a9415190e886df05d41b74ec785ae0b6c15182a702363b1c81d4ec99d921bba8b1c2a50546092c78f4fb5848a2a761148fb4952304940a4812f153a4204548436f8ce20dba7f4c279081a3fa28b0c43721112d662488b58a2bf058c8405089807603fc844515d8156381a840c48b20753a0e0948e82a0cf11fc5934e8399ce42040088e82863302bc18c9066a1b7090c86d515b8a3214f28acc13f171122f612388bca2af344c0e98531041145560948c349407280c3a3408b807e022a1d0c3a10db9454e7dd90e71dc5454605a8440a29f1cfc7ddc0491f753d161378247062a08c26c7c1891d5a120c7a24737827a0aac11f86590e6d227e18a8fa304620f8c6c7486f913e1bb4437514d815e419a8a5c481025a36f27e7c04907e23f3a8a4d0d1196d451e01882211d41438e0d5879ca18f195c863471d848e3e8a2b7c5350baa0f1c11085210ade1c72705c3c7009208847058df48e6f438c39b8594a28b021437986eb134522f624581631179450e3af8fd4a28311fc63c50fd89ae2ba286bc24521ad41a687e825b20d144fe392858ea07b092c81e4f65806a3d9289ec4c50b6944ee38b87729c8f0f8c72351398a42253a89bc7ef03e61fca89ac6030ce91b2629086c8818300dc09e82ab018144ce39b90e2a263090c1208c70a25f44b45a3803716e144b601a803317f1022e12e808a835f102c0d7512b8bfa14b252bca5914ae0ba285ec26f1c65408e1d683e72045) (ReplayFast.packedGroup 6 0x43a456d4529830a37ba1c7c1491d0d0dd629a8ea111ea159c47943698d02363a197c26f22e90a96177860905b20a9416d82a70a7e01842b685ca861b27e45248a0085df0cbc11d86090c0a17e416b82cd054a0b6c15182a10bca17ac2f685ff0d1a3504177830d03da14a41ba8a6f14e229d42af8543046208dc52d8287051209bc1f183e9146e0da420986731e3e245a1bac32f0bd60c342fc860903da14a416685ed1a820b5c30285e50d1a17fc11d82a50546090456e8231050e0a2451b841321c2226447c854b11e10c362f5832f04760a94151830d071e2ab2186c5ed0bd618142fc830d0ce60cbc11d85eb0bda0c3446e8543059a17e46a082d70c0a179434682a505b60a8c150915f04620a1c144826f06ea0d9c53c81b3155e2a6454984b5030e4384449430d8bd60cbc11d82a505460c341c7c91906eb18242fc82a10a4e081a186c2ef065e08ec15282a30542157c1b4828904610bbe1278aa9065e08ec127858f1e7a17ac2fc86090a520b641668039045e17b46a082d70c0a179434685ff054228dc20982ef044207bc52a89e113ae1a844ee42ef865e163c11f823b049e3cf42f585f90c1214a416c82cd007208bc2f68d4105ae18142f2868d0bfe0a8c150898312c625744bf898712f20bbc2e7830d06ea16cc350872f12ae1cec144838f12d1163e2f5806a8abf157c1208243154d157e52f823f14c1150e1cd858e865f157c44685e50c1218142fc82d7059a17ac2f684010bfe2b743468d41065e226c02d8eff07820a1c1418527078a150c46d8547129d0cbe16685f90bda350416b86050bca1a34197855f0bd6325456e85ff111a013c48e891b0c120f1c29a8543051e0a3412c8529155a28dc110841312d6263c351898a8a8726cc4e489c708261a844db432f8abe2234027891d12360b6416b82cd05b60c8447b832f1136093c2f58a6f1f761d043788f4b0eea2a7a197c3210abe2234027891d1236179430482d9059a23dc2a1889b0bd623741178aad044214d444e8951131a0a3c19748f78642223415182a11dfe0a24141899b11bb18142fc85eb0bda19d244dc55f0bd62b622c7c6050bf20a8c150836906ce05bc339455f911a226c1418eff1572226c141888d19c2011416685f90bda350414685e50bfe246c2ba85890ba6182446e85290abe37d43a0877d1e7a163a46ec2451137162430485f90a4e0b342fc85ed1a82223420085e50bfe013c16c82a11e1608bc46d889b22722aba46dc9c112a6152c4e3489b911a013c16c82cd08020a84785822f05ae18142f285ed0d1a2374446804f05b20b3420082a11e1608bc2fc85ed1a8217942ff86a1113628dc20989ba91370b342fc8d41129d223648d85e50c1218142fc82d7059a226c2f585ed0bfe1a346a0888d153a14a40358ad31e7a26f44e289c10b661a8c4cc8289135522362f58ac70bf217b42f58605111a091c33a488d848a226c2f585f90c1214a479e85ed0bca17fc18d8ad3051a0a3c1668d4105ae181434682d911b6104c44648dba1aa23dc46d47998f3235ea48cc2870461226e2f5806b1232246c2ba889b0bda174c15282a3149e298c53d8ad3005a35ec1fc80470dde3594674865901362ac41349058913717ac03582cd0bca17fc2fc85ed1a8217ac3048529113524662f286090c0a17e416c82d7059a17fc52785eb0bda093c2938ac70d1a3504569822f155244e451b8221051e09742098675123124762f58a5292371794566491992d6265434e86af0d6a28aa48bc2d905ae0b3416d82a3054e048c2728a5714d60624488c68109de251247bc991141522861e4917282d705ac791432f85460a844ad832f12c1227615182a112be0a8c15083290672256244dcf3d11d62284477828d0aaa226644e889b0a8e22622e7c98312f2261c35085ce91cf0f3c8ce48b58aa6215a458c8b1064622d246dc9e90d5e28622b5c8e511ce1a5c47445698bd6406c68245658aca246448e8569126915962b589110aca245a2b5c56b0ace246a2bcc5790a55234646888f70762236a51ed10b1bcd0dce1b98b8894770df43474a3992aa2d948ac8b4682672d545c48133168d28ce6558c0b02922e2a508ccad0a4231da4aac955181204ec62b4955828605245f6492d84520b92494d14d063238c248ac3f71c2d0b9601e88a900e509ce172827286e7455462b429f86e60a7a489c913146624b2489c9291226151c48a49298aaa158449448dd92aa15844e248d78d5a1a6c49d488d8a7e28da24fc125093e235a445c88d11ba224c262888a91bb131c26488dc927b0dec0db49258d4224f2491c923124a1a5c49349898bda106a396c141026a308a09cc13913121cb40a48be4931304e45a948d982923002446c8e911b2132c4464975848a365a36cc6310c661b62498c9311b863252498c65b0cb232b2395c72b142225d42a9856b131124be498892f122a153448b492f8ace24ba498c919126a154449849918d421ab451d49738aa223d2395ca1112ea28f42ab89908ab314742ac8972827328e43958b4102722d2a395c1310e5528e60a3872c946f157c77c4a31828e30222afca310a92158c2af898a946328c42a98557130528c64bf856b146126ee4a68561137528ce498854b1231282e51c8a370d362862502d127023515662b085590fcd25ce3f488630aba215a4b8d1cf19b2)))) (q (q (ReplayFast.packedGroup 6 0x166c310859d0082010c10188b313020f1432f86650ce204e41008019005601e47d58d3d0882109c21f8443067e24866548ca31fd6329a19fc269067e1d2438283751ad22ca4597901f16590dd65e48bcf203e2f3219fc3b31e2a3da457c407985aa0b84179823705360e947088079239a0dd419f8a73115f29b45338535203a29da1baca4d156e0dd455a433f867e2a3c0a3892e867f249c4dc8921067e22ba493c94d124e1a9435b89e5067e24ea493c9270d3e2392493c9db067e249a4a6c9cb136e15444a649cd8b36166400d8fdb0835272e35286b713a126e64e589cd0d4226e24c0c65f0a46188431884631f56121c22b84268273167445986430c66080400d85230b321674310859b1f56254409c86c307c226041589020930318cc33385248d870ffc1f541398c8618cc0218041002e1b0c69a8eef0d26388433386652142273c0c08139125d1b0e3618d2d059e34924a7c2dd0a7e34da211c015080a0efc2118e388c6f18dc323894e92df25bc50389810aae28ba4e7c2dd0d0e14f2054c40d04f602a2306c60d1ab927266a98f3084270c0c10949c78c8618643618674938b0b6c54d49c1a08e0de45a1814b16d11b9630d8526845708ac01e8077232e0be410243798dca46c41bc8b828dcb411c5b1442d8922102c8c440dd883e0374372842c937b1b3c44849bb82260e04446498f890a12f22dec61d1121054679a85bc829f053c0cf8150815339fc054498d9a86067c5b2812716a91b5e2e382190b990de609f81451689021601a823d01090d0668a84d083ff07fc4b6430f87fa0fec6514103820614441e78077061e107414881de861f0f3c08180770a220d0484f830e868314441e780e706f217dc1a04379879e14444c7898d083a26ec36b80e7020614440f083cf19be01c48498e8f0a220f3c66f810300e2424c6c881bd06f208e24ddc3cf0e0526361e7851101ce040c4c6498f81ce14441e7810300ee18fc4c6c9d508f511ce4c7898c861f11cc187847886f30de41c08db6931718dc83d473384e23272309c5831afe327439942138426184a49ad043126a262a4cdca23144a1abc4f6419f833e04ec0978c23029202dc0408125133604e458581030a22443a4cdc13b025e308c0cf81471612432461449938a8234bc10d8ce0833f04ec0978c23028e04944c9899b1852067c5d949b38f0203dc7fd419f9fd20bbc2858401073635cc0ee90a7020a067c1398a970f0126c62ba89af8d020fd44d6c53514063eea4cdc12f028e266c61449ab9e9a41542178662933726ac092812f006604ec61189931336142c02380951f1a09641cd8d731eda077407581852332026414986ff043a37aa4d5c125025e00cc09d8c231326142c1e28e9b073635cc0ee80eb08ca0614745911f033a0fdc622499b824a051c09780330276308c4c98c270a16266c614839b03ba06147c98c3911ee3b24619499b9d36142c2be8d050bd6441c1fd8de3083a410c2318c311856074c1ba499987c2105a1dec6370c6a0ef24c9c12f029230d24c8ca2b145a1abc4f9498f931e26bc34b89ac931f1a8c34e89ce931b274c4d886af13a1262e3388a3c930f124c7d5497f92fe168a1a5c34b046d260e29a881e92ff19843368d98894711fc32b84a292d719146c1496989de3c9a4b1c7610e9a3bb4253496188fe224a4afc4f9202125760928dd4925b05846ea462985060292064c229125a465c03b82050c52032247ac57511e9256e17985a292b30d641d249579e7622da4a9c8b70322120c05591710df90c5e2c383171b6925461fe848d07d5253e2118faa92530c5411b81eb125124d61f48e671d1914e632081b68783017c29c83c0923b09a448dc2571f9524662bb85df2085245e01a914491ef09046bd48f58baa3b3a476ccff1c0923760db83890b92236e2e685190a7d22766a48fba913742f4137801f19c109f61ff85eb1fba09e477f827c80d3012470180689133197470a489380fa434a448c3011a81184e1c29064855b184c19c82ac86ab0d5481340f18c3e3c4a074c61f05f60b1a071c0e901c5037606e80f0911b0d4475f48899c8e43d23aad1d71a6a168a33dc1771f05182e2d486950bb21a0469a8a131482154c2ab8a450c7e264a2afc2db15360a8c548814302522a2c55e8e8915290b6e8b18ac70c1218142fc82a105b6298c01f824f22d22a2c554852f15620aac2af8abd0cf6197479e89de8abf0b6c531916922c60bbc302850b02da3c0c20e8b031bc6119428642db85de181416b860b05b6157c285916d1e063a6c7f48fe71eee1a4c0de888b1581157e55e87551582459c54a848105de13fc2af4755957a1444177847f0abf458c03d8ac70072293c6e98ab91f9e157a39dcf550b3d1cbe1308e1c8b9f08847cc45b39f921bba2b6c57507f21d5218dc5d511d900e67da803922c62b1a01cc0390b520bbc30485f90b1214bc79e85ff0baa0c6c51785351571157e8748acc807300e41778543879e43ba01cc2ef1bb6150c2af803905b6013c16b81bb05de18242fc8a7b1572063c80a83cb11222224296855b111d00e601c855fa1d22a8a01cc54305b6013c16b81bb0abe0bbc15182a7079a0f3c85f812321d229c401c8dcf007e45922afc04f14fe013473786fd0de2157c8b090890852129455e455f85de2a2c1e68f17157913f627e84148a87) (q (ReplayFast.packedGroup 6 0x3b8a221c44310ca218c35788208c5b18b4423884b0d562112323c7c70f861aac3e2462d8c5a219435b88688c5b1ac435688628c531ff435488068a03140435386b910d515362a686a70d6621b22a6c8670d3a2192280c8270d3e208a221c443104a1aac41144438d721acc43444278d72211a207c2190f6a1aac3db4281826e30a210cc28119762b54569821907be103c2f585252045103e1408cbb15aa2b4c2f5848c8503110c323842718be18a42078b2f078e3b4c608821907ce0eb401383a90486090464c8c7f1ad61ccc140444384321e9a220c18f1cd5103e1d4840f0882331c2808b990432008487f87a704823212220c3df222d103e010801b075a0ea41e7807319da0a0610a8440843308641d48ca90a022e44140840f179d10ee2aa87b4881f08ec12c804f18fe245c59742818432110c2808b9115aa109c62f8ad3028604a409d8281196230f46088d99081e10ec7f84443875232a402683f30a022e442138c5f04320f94012824d18fe00d47368e6b1b5230f2140c5011722109c62f83e707be04940948da1187908661d683a908861b3410c828119b6153210cc6cd0886174c31484270c5a0864220462d804233843668647088618a464c823b084e1b541e28c5f165e2f3c65e8f4b0dde33a439f90f28a9b0eb42a687e50aba159c429862d10bd1b5622185d307be1062366c4430ba6109c1f383ad07be0ea436686cf0b96085429f82d105ba0e9414c46cf8ba60eb41ef83a904ea106484d853f08d219f2366c4430ba60f9c1ef85330b960a04221854d875a15342a885450fd218b43f146c38a9a15443f44219875a006c01083a9042a14fc03782dd04323dbc14c467d8ba60f9c1ef85cb10be0a042b387e48c8f14045c84637874a0b4429f462d8c363d5a221c7b30c520eb41d485e5088518a61d48ca88c2708543ed459d80420f7c314459b8ac2208a2ccc351046d15961a582048a03006c67b44d590aa1f8c2b38856895f12bc3f8832b0ff512be19283230fdd12ae00d808f06b20232246c3e704be25fa213c3a9195214441d68427088714ec220ccbd0a6a1ec2213c3df0847179420d440f875a0eac5698ad50cc50fb6121865d0112343c25443bb8c42149a199c7c110120ccc4124379828e3d921bac5f722690cfe1388612854f15f418a8255236e08da100c027046d04e618a82551e35045612d900a8213357c7874079854e02d47d540418b361674100829b022a199c03c8043040201042ce859b02123b640c141098a4604242cc801b022a1b5409c83eb0d860cfc367859b0b3a01e43338043040201044978ed905e50cfe1dd853a8273166c2114115822a0de419f840f021201e409c8043007a0104015859b0ca6106c1e283ed08020ffc1fd81d3084e24841ba8441024a28e45198dd9203e1bc46578f17181d1106246901f195e11fc221442796522cb480f8b24881f166c7df433f80821674459833f14ca103a19fc04114ca166c2ce859900f222cc1bc81390086010400d8b4717162e2422083eb084e0cfc694444187fe0fec0e98b8f203e2e1a213c03d00822ba40218b470b3a1664459811500360fac19f8b5501563f744ab8b3e88470f8420d437980820de45c8440f803616642574379822a01e409c8043007a00ac2cc859b182232c4597814901061bbc6e9873f0c6e32a47dd8cbc867f191c4c34203833e080a08ac59b0b3a166408488b3022a04e429183c902f5080e6a28c0882f718dc29d411589d2042403c80430402010400d802b002e148c2cc86210b36194c20783eb0c8a11f433b8fa908d228e4497817b022a0d448508a651c2a2afa084c07900860804020801b002a148c2cc859b067e04241bc8203059a0b64696872b0c5a0b2c1f584d5077d080e21186610b36080419f81090406005c7d584270e56117c22044238b360104100804300f20cfc08483790036188433b83fd0c890de633385010d9a0de2084c59b04020cfc2ce81090d9a1cac459842286f3060c2b282f393820de40a08145027a2d2a084c2f30956010c01e8b0515160f1c0848c0689570bcc01e804109562ba453183c702122e1a255c2f3027200f429185990c42166c25586370a7619f41e38b2f1652182c596467d8cfa328a255c33f09d201e401585990ca604248e68abd08fa12aa33ec6210c6e14ec654860b194d0bce2cd859d1166080417984238846348a31bc3ff09b71b5c16585c68847148c786821908460b2a257c95107fa19147d54109802a16648e683fb021112ae0a48e14840718d410144238b32166c6f48f490b32108c6f486471f55123665a84878a6a3832221c4eb1c29109e31a801b0a46166431683eb0c8a12347d541098c6e0efa03cc10900f20cfe2cd841c85e7232c44a85511199042625a801b0b323f6c3388019002e167408484db0cfa0bca084c671003216642ce82f30212005c283859d0b3212ac25a896d02420dfc08e84b1067e06ec0738426867f12d4255865f0b3216748408121023a3eac4b6837f05ce06ea101c6310e5504262cd91b900f3010c01e801b002e148c2cc859d0c42166c459898100f210041f58fdb0c6e121c25782e705aa11d47f4810880f3166c2ce88b30cbe19943388201002e27341f080790962141c22884271f560b5417083a5053501e62cc801b007a27341f086c30a46348c78683ed002e) (ReplayFast.packedGroup 6 0x12d440d82c50ff607cc63880bd04fa0f9c01386190cea192440484af050608e2162c20104fa08643128edd0cea208c321828b8d42209a084c27d017a01ac100858b0fe20424411828d05890426100827d017a01ac2c587f10432196403780210f46042414687da821301ac1d4834502120a2c63a434598e23b740f987fa851701ac2c587f102de05d40b181770212312c8978c2716e239b42ce8bc0817b00843d1820104fa086441080bd104a110c100821910421ac440d83df08d23e5a05ec3e7075a009c1d584b510361a9435b8827104618644e38d27068901be3d18027003601bc05e834705160d8c1b2820c868f1e8c013806f003602f41048201103a008413e83e500d607f4106836503e2208c126c63f0c3a1c320fec36306be20942c587f0817b0804037881d04fa0934412828b00d6162c3f880bd104607c40fe82c58ac21f6a0f8c81d075a009c00d83a9041608540f840bd849a01bc01083e5004e006c05e84b90c3a0b1431f820a817b0864100824d104a09f4145806b0cb200843d1801b004a12cc40c870b08da1fec3dc80d501790a2e10088250042086441086b10a06206a126c06f00421e8c100827d043212d440d824d10421a9435b8827138e208a126c201103a009c00d824d104634e4760424d840208643508827074a07c62a3881e80df008413e83ad077609f41f283ad0c4e1c32010c7a300420f9c100806f08762092037c20104fa0864037852b103a284432b806b104215142ae86128213162c0f987f106be1fea037c06f0432194c100844310461ab440d8697104e0e9440f85530826205a037c21904fa24c41f3802700de0d7c1a5406f804e006c12c8109041900863d1821904fa117449881f106be01bc126802080df086435787b48043086413e834700de1ad435983ad07520d64010884510aa2004229883b03e61f9c234882d042a0a2a1a3cc7b0cae31da145c3b110b901be1d48ca50cae3282010c27d06b2086435a806b0cae31dc1468a11107e1f8c00d802108da08840378b2683e30864359827d07ce009c255840f03e20ddc1ac87f510aa0d1c2c5828b100107c613e83590a5e1f9c3fa88550b1607c463d452f84fa0d6410c806b0cae31dc29783470b1607bc3f1452f98ee09f403583590a421fca255c21904fa24c41f380270036159410c827d12620f9c013801b081e357c1a5820c881f0864357865304020f9c0138443081e1cca22ec3e70f6e1e8c21dc27d0cf20d940138598883321642a386cc881f08cc1f380272336193c11b435b80420f7c05180a50b8a3d7a1acc3ad0c3614ba1a3c3e7004e0d2c76e434586ca08da145c06b18f607d43fa42759516198a101c01b01190806100827507ce009c1448c9c840309d4145834907ce080c100428b87ce080c0138275068e086421d862d07ca00941458121023a0d1443288630d2e219c1a9c4dd05610d1621d840e8517086421d864704ea12ac10c843b0c5a006c1ef8025083239f41ef845d0831080e21d827504fa08641f283ad003600941a98359068a0d6c09086470956035c313828b040512ae25583e5026643144c646378266141c4c645bf80360094067846101ad10ee1808d2d04ea10ec1ac88910c3a0f9425f84ab004a0d14090801b0e16035c09987a288770f9c013843b0ab30f7c84d8469083109d613a828f07ce009c21dc28904650e961d683a90b7d0a1621d87b084eb0f9c0138275050a0a2c1194275843209f43d983ad0752176c2ec8cb90c76430c2ac83a504ea0c0429f86c30f6115661f383ad07be0ea431d86370b9513563f588310ac62162101c55909a904ce10181328f8f188c21e47c5821a30a20f7d13703de07c43ff47c38f8221b4354884a8f831ad434e88508cfb19f443486bb10951e9e1b090ca817b02f4600473b9a4e08da399c86b0d3a21a236bc3891a491b3e356881a8cfb1abc35a88468b7f16fc29d4613875a0ea4309881e8c770f9c1d683df0752253a2fcc6330c8636622a4c8230a8e2072175c41305490ab617582ac854b0a9445a8828854b152415245578aaa155c41745df8daa1faa21dc43b0f49123629a8b8e84fb17ac13e42a58a8e20ba13ec48d04fa0a941d483ad0a76086416682d705b627145588ab9159a0e941c68982854b086413e824b20460a9424683df0a490a961d483ad0a762aec56885350bb22172084c02700360422102cd5f040909f613e83df07ce177c7a383ad07521c2c15182a505a20c1431d853f1b3217e42e386430e7517e61d683ab205a14b472742a587ce34b46a0861b0b3d0a8e16685f91a8109f61ef85df224a0f7c1f385df1e8e123410c83ad075209f442e82150a7e156416c82d105ba1b5c399885484fb09f424683ad00360f7c1d4867d05420a8c16682d705b20b6c5588039054a14fc1d286cf095e203a33ec3df07ce177c7a38219075a0ea433e82150a7e156416882dd0dae1e9c42b87338e6604542218e1b147642d41d2467d87be0f9c2ef8f470b8e19f480487331a051e9e10c86ab0ace1f8c3f5873387ce0eb41ef8dc50c8634ca246c21907ce0f7c246873315a2177c7a3473387522aec31a85350bb217ac42e46cd8d9a2182246c5eb09191b563ed86af0fd11b3642f86af103d123612f83e700360ea48119043091a27148348039149e2ae455e821d00920f1c67c8a631c6a))) (q (q (ReplayFast.packedGroup 6 0xd3c0f8881d02121fc20a7c3451849024e1008219075a0eac69382b1029e024c33e88230d9e2092049c021024a09f41f2801b004a07d431180d7097619e41a7809302663fb451c414f87560eb4693864f0042049413e801b004a047466e814f069a3d84337834f01ae024c099414f8042049408e8cdd07ce193c100827d0432110c1d2919b0d9a3ebc209852b05490436404812507ca043414f8c350e6212fc38c814f038211843dc411d87ca009409083530239098e39986af0d4621b2101c125040507fe1008219054218942fc88270d42206c0128021024a0f9413e81f5024218da0eac27d03ea0084100821903aa07bc33c41d58f520a8431285f9004a04941f2812100361a8c1a2881509620c9c06882f903de30a40ff82c303aa1f5a126c0d7086e085601081250036009406b8623040209f410c86730b7e190c1a2828b103507f610c820100420834092801b03fa209c350881b0962206405f80bd1802141c5f68141011a2d1a106c12507ca40ec5458a95024e27120fec6430c6604941f283ad075600943318d990c46206425d80bf0d8a300408e832d19ba20220f9c219075a0eac35d86a30d7207cc311843d09620d1442286330c860bbc69e41f383e607f2104c021024a0f94012820502423fb415841fd84fa19e40108125003607f413e8679004204941f280251e210816092801b03fb225c09941f38042049410c83e5097607cc0fe8c01071a0cdc1938bed100e1fe427b82b083fb04941f28025025e1b1408e8cdd03fa07fc3fc80bf101507fe19387c483fb1f2405f87cc83e70f9409284bb075a0eac012866f017a04bc31986c51a4e198c08e82ef152a1f440868810825f20e405f8806817b0eb41d58a8d04e902ee10c80210402208c05e84b1106a049413e83e5075a0eac01282a103ea0484409832703e604bc3de80bb151a198c600412f8c4a0a8409283ad07560be474882c70cc6098c54b8a8d025e29920f9c125003600940f980d083eb1894324834d0ce907ce17c8625017a04941f280250242204c19381ef058630a408687d303ab07546288d8d02522dfa0f7c3e7004e0d8411b40e9824a006c01280d701d105de41a827d0cf200840928027003600943398d3b0c4a215c40180d7017e03a41a7820d0fee04260fa8bf881d304941f2801b004a04840468132817b04941f2801b004a0d1442386330c860c8c1778d990c46189425d80d7106a200c24e806f817e3022010c0e9017a01bc100827d04320f9c1d680210a4e17cc31084430cfa042439983a523361b340bb81ff0bbd05de2098556821309f410c8021075a149c3108358804305dc07480bd00de00843d1820104320eb4013801b0752082c10a81ef0d5e106435d83ad0752085425a8347021107be0bb80bd004e006c106820b01d201bc01087a3043207bc25a8847051a0c8a0f7c3ad075202f400d8177004e082c10a80e910be01bc100821908860bac33e417782ee03a605e827d004e006c0748ec1075a1b92074c1f300de08641f383ad004e0eac10e80e9058a15340f78d9d0c3e1cea0f7c21901d201bc10e82c51abe02f40f6802109321e8c3db86b30d6a07ba074c0bd0e160a3407441f383e61e8c05e827d075a009c00d86e5041107ce15781fc83df200442288550c2a0ab425984530e5220cc41d875b083e10aa074c0270036081410640bd80421e8c05e81ef1dba05d407441ef817a05de03780210f4609f410c87b50d5e1edc10c84b506c618946988344817b01bc01087a3040209f410c80bd03de0934221867d00d60d7c43488030e66162c32c87f706b605dc63881f3051a177a0bbc3a902de05d40b18177225e0a3436a81f318ea312c6138b711cda2f021afc24d04320d66037834b8d5e1eda126c1ef00de00843d18219096a0934191842710890c8e35e86bb10c5093610c806f03de1e8c01084b5068a18cc25b80bd075a0eac177866306961aec401832303e607d4126828d0fed0c8e1a28c71071a0c8c62588131dd633721a5c847069615843f0434b875a0ea410a83478a8e21021a2c34510a21a8c42343458d761aa4435424d8fc21aec3f441ef80de00843d1827d0432093425a861903de0abc4e3863f0fc21aa43f642c58f46008425a806f043234e43f386bd0fc10abe3188021075a0eac14ec2a30cc507be12686190f46008425a80bd0a3a01bc13e8219053a1814554867506ca07ba14ec6190c620eb41d586631b32271c324862903e631c4191880d0d522052126c0bd0a3a093414e84d503fb07f4010429d80420f9423184690971093605e806f00421e8c10c83e5049a0a7415787c10972152c2b183a508c620aa157c4690f56158c05e429d8c1e1ad435984991002211422981f3096620ec1568833083e1e5c394424d817a183c03782190d6a1acc01084990f460934400884508a612cc41d8833083e10ac3ae86e3055e11b43dd424d817a183c03782190d6a008424c87a304fa01ac32a81fd0fb21f8414e84b308a61f743ef862f083e10ac3ab875d0bde1b8c28f82ac83fb0f941264109907e1aec42b40bd8f5e09f4295406f84fa01bc2958201075a0ea440e80bd021220940fe87db042a1b2c2a4881e83fb080440e8109104a09f405e806b05de01bc01087a3075a0eac162836503fa198c0f78aaa858b08042cd806f0402042441287a30042) (ReplayFast.packedGroup 6 0x109e01990b08273055c09c434da2f63b8461142dd8062173a06bc9a912520c64248843901ad082e70d8607092e17dc29640d78bee0af424b80af02b6035a0f3c0af0051031e2a7896e818b143c6ad40c3a0d6159c4b9405983ce010c02c908b0416030c06280c706990b2e16e82cb1a6d089e1cd81e504de3fbc86b826b193a089c1f18780883f03f479f441984b23e9a207c185030e360461c43eb829a052409b8c93234a30021f3c4c7118d0c9e240907c8387195c35f86c10a8e070c193858c87cb15f412a8fa283b708ec4b1415d886e05740ed43df8a263b6a1ecc62103e9028612580a0878305bc4d540a1a07a42f4137801f052e0294050839b2036065472943bb815609f21d8cf2f030a138a1d6c6ef1e2d0eae0a6910c8753195c21f84a3099610a435f863908ed0e96124886e86fb03b40178cea86ef15fc69e43718afe26aa1b5c57d1bce09721b0cb150a422caa1afc30b03ed0d6e0f2825c84fb013413e41db9f62076c6ab8f8086b3095c2be8cfb0b490d5612b857d19f6256a1a9c1551af90d3e11089a4869b41fc79c434b8cba32621a3c93119610d161dc8d6d0b690cf624582c2866f160c15743339dca12e2196c66b08690c9e1ed8dbc8647091c18a8dac81f303e403842f981da33aa175c57d1a0d054603f8ecc8037006c0a842c7803625aa072c01b01c9038e00d80e28187006c06142c580363992161c01b1b0d0ac600d8644855f006c77942ad80363a72152c01b1a010a8e00d8d088543006c1f54029803600a214fc13718450a760c18882851709a47d74285803645aa13ecf3b1c5107e62f186848027004c1ec913f03f109d64b186fc84c7377400f8dcd023109762be895a84a704c44a9424d829a314210cc14d1b9108560c883f7026e39aa106c4810f09082634e86a312010816261818f1d3d000e02683f31c0e000c736420380362d3c79a868e84032824165872a83ff006c1fe84f507d636ac6bc8eae83fb01241e3847f0e9d07ee1e48f7083eb08cc4b68e4a83e7439c7964069805a01a20f8cf8b191d009e0a18440803707cc00d81f107ce009c88441f3803607cc3da85ed0ab107ce00d87a503e6159c3d941f38c720eb41d485e30a760a120f8c50f213507be1f485c2827315f409c41d584be398a0e8c401131102ee35380ba8393121483040938066024a0e0c1d106a905de2798794829f0ffc0fd41458c3226f2097c405078104761be86c682130f847d440e984aa40c205fd16d133902f6019908e80b301643ac40bb8ba627f205cc02f1fe9024e12190b2811b0e9c83b406f828a4142012c1911845008626c81b68037086413e820100420494049806f017602f400d8109004a02342a6806b017221b432b8c0908be04ba05cc0930432006c0468021024a02f408480bb04021a744028337017e1efc05c8c0106d60c5410240bf81260864037801b040211b4012408d80420494049801b017a042405d806f040209f410c8827104a1fec34c882100d6195c60480b9017e1ee42338818804b1f0c41388250d36206a00dc0e9012618c41d683ab053a024c30c80bd0042049413e83e50036009433a864902420234086c10d033e2dfc0988b54821b30045f18135168d03a60498619017a02ec0108125040209f41f383df0cf219cc6d0864906ce094c09940bd8176024c01081250036009405e406f81261c2c0498021024a006c012806f017b035c23380ce80df080407480bd0ff620940498021024a09f410c83ad07560424498836b1a4e187440c84a100dd03a60498619054617e205ec0930042049413e821907ca006c01280bb017a119c25f80d7021a1acc074806b195a1284419410d8042049400d80bb004a024c05e846701ae0f9425f8805106e0cdc05f8c0118121274425811d040902f605e8021024a024c05d801b004a033c084827d04321acc074806b181a200405c87ba82130f9425e845f097d03a6010833d017604941008dc304120dc412e8a38817b008409280bb0036009406782010f7e20140e480b9066e30045f6836b05623fb46aa820481771c2c049c7b5012602ec07480bd03e60a8431285f881d3024c1a58218812702ec0128021024a0f940498121040209f410c83ad104603a42218825066601ac1d286550cae1ab4366881b021a1f2c1c484dd0d1e17cc293854881d3080441180bb004202f410685f90c4220742b085470c2502f60108125003600940ea824c81770094010812507ca024c0908201043202ec41188270d2e209405e80e9021208540994109840202ec07487fb104608644138697104a053c01081250036009425880d703f903a610c8201017602f441188270d2e20940ea81fe817b080c01040bb843208040a782630176140c05e821503e502f60128021024a0f9404981210406075409940bb8432098c100814f0a020084049881310c60c9c17780bd017607bc09283ab01d2188c2df843c8177008409283ad00360eac01280bb0962198c40180d7106a02fc54640bd8042049413e801b004a19e405d84b11006035c41a80bf1801024e0108125040209f410c801b004a024c280814f0212098c32481f51ec2035c0f988351006218c05f833702ee02f4600410984320804049814f0a020084092827d003600944118821104e1a5c412864903ea3d843fd80d7103207f405f86791a76)) (q (ReplayFast.packedGroup 6 0x15261f4854885c71814171472983d2395a168c3ff1d8906f616881bc8e4b124c7be41c38bb6070a06bd03901ad08162d4820480b317f402c431783ca0e6c18b8fef0d1a13621b6c5d506d91c7615886728c9b34d4345864d09711b4e28a83a30bda1b4c86f47198bde1c5400387528e2b15d42ea8243132d1c3e122870d8a2a17b410946fb97d60c8e38e83e906451b962be910704960d62371c68112f91b768a48cb28db72cac1b085d5142d1b5e65286d58bde323a369c6db1c461b7209bc13701111b466a483f9005a3af475046cf9912175c646459395de2e542b78ba281e733a4673809f01e60442009c57500620fe403e85210baa08842c980130ea51b362be824b1f96395c6ff419d81d60614016819c8b5f16bc1dc46c78a161072362c24b06d51b0e2f684148d83090c04444a3808e128c72f4355925a17ac79283548d7f19fc0c288ce8cd3142433446bd831e061c5ad46bb8bda3fca35cc4f5131d1a960f282450d491ade0aa8dd48d5f1abc270411d8a16431436b811d03b91ad61e38b26859f1a0416744339d1610cc0ff44038806121415046b18bda3eda357c6d709bd0a8e24283fd05451ab62b78c768d5715bc62542138746084a354c1871cd50e461c8829a8d4f365464c4005847e00121d2c2ab074904f65c0813d169110660ba84188623091c1888db287230e5c1c8437ba306335c6b543598a62395c70f41718ca605c20b4ce1b06b1039624882a081a3141c0b48d21086e03f41ab804301a207646a5802306f60392244cfa11a460a8c1bf848883c709640f18d6a867f3d3c19f46a5a10a25d47808292852f191412e86211c9504c657e8ae102622b7a109ced907be42b414b821303b9035e06b83151e851a7e196869e8d4704f421d46a184ee3c2234fcd790af51a760c291be8d37308458a4227844e1dd2213c243084d1a660558191021e44ec7934685830e39d474c467d806200bc5fc466b98423dec89845c38b86328a331cc2118ed19860948dbe8bd319942f486448cb739a47fc8964817f0e6c05f4655832a1e72327d15b1cd2448c6f646478522082230fc9e7159209b407040bf848e02fa2c3c5b50a8e1afa070c0e103750f7601685ee876317d43c8436d874e120403d857507ba1c5404687870e8214d43a783b30b6a002421f867f07610d9e0ab839b048e0c541b683670c4a19cc2c3861e841b061c10646458afa445231fc2f30306221214ec2f30539133668e829286db055c1b643a98752133231dc157115918e67dd81510e810d2e32b834a8c6f19fc6c5459b84de091c44f444b8486166a002c2ab0009101e203805b0896111c1af463388fe46a2317cc21178107de12581f68c5b23d463a462991ea316a313cf8b0c470fa44d4461f9e32390230ec6d10da5153e2a78e548c2b19842d141db83b61bf2309c7c70c46433221cc19902ae077215ec2bd0871183e3078a311921183e0a688d885030a04648813518690a060a682808c173b2404346038e1e1dda2fcce010b2517be2ea8fa48bc70f1c78a4005800a16522efcc8f028e301a2e7d049157516fe04385bf0b8b04a43968c288b872f1464785b3186516fe5b2872d18a116ce7ba86ef1e8116ae01280988b4b0fdc221c02d088516766cd86dc8b3705347d6821881c7008c07145998a4231e2002c7250009162e64182ab18291416282911c859f1a54167456d87f23a62199c67104be410c82683328acf063c7eb8e73087515968eb868b0c9a0a8225bd0a100460b8a1b7c25f06dd0b3e51390751a6a0b3c25b4563826a36fa2b0c6491a65157612a857d22310576283815c8ab3475c3458d352319147e32d851e8aaf38847b381f6810b021468783aa8aa70fe467485ab1125153e68a8f26861b4614186854f0d761aa4522454f861a46144fd86a113ed15362be82510b450b3e348868b059e17cc6a044cb8a9a132c47d86a111fd153647488e50d3e238a13fc40d04fd15261f091a286b709441ad41ff890a07fa297c3f113590dbe1b7852e85c7180c17140e3802e038a054ce43015106f616c81bc8787101c1e142358a1e08d22a2c437212914e6261860a82f7145c0bd452f82ea24d2064c03d01910b8e2fd8d1a81531744054427380fa15b20dec2e304e5039607281bc8a3f053470a4431886238ea212c5f50c0219da039c03d00e608ac6e840e3884a038c22645138a022f2462c8187186d14060128bb903122eca25fc405025e0ef425f44f7917623bc35188f089b322e487091810d76240a26ac8fb11fe1a5c47e44cb8d6e1a9448144bf9ce2362417444b1896212fc35c86a7120512fe47d86a311fd12de4cd84b714521ae44f844b78d661ac435589ee8413406410488c3118112d649188d7124a24e221cc43901a512ce4c889f514521a744f744b1917e230434f88c4895f41b42b3855d11dd0ce645388b106520ce445244ab87120e142e6430da30a347c51186a313d902ee4fc830d148e02ec35589fe89471bec04d445181da011c73043c380b645cc22883c28943259c4bd869d12f9127629b9032892f063c0a0843a88ef16cc77044618296443222ec21d00c9110e023802686bf14e4051416780aa3fda079c26906bd02b602182bb02ce03cc05644418be244aa21ece1b05961a3c26d443b89de413a21ac2671bcd10ae12b8e5b00320daa012c18f0049) (ReplayFast.packedGroup 6 0x11fc7ce875f0ea218da24ac09d007e30845b88b651716063c1fb8b8d0bca16a404a8321039e06d45aa8483092a2ba40238fd70dfa1bfc38087610e221bac3b78537171213b48a58fdf114514de1ff8f97078a342a24ac03f171a17941e78f87232214ac5c885db128d124e27c8409230d12260c382210f450abe2ee8577134e190c157443189f210243db43bb89f2374a1d6c49109f202c420483c9088e44a42dd84df020214dc344427da35e140c13e42af87fe15dc2ee8f471f56386213ec5dd018a3ffc16541bb82b63b1c1f48d171d5606ec80982e701ce0af42188da4839f025406f809c828325842c6409d8282257c0a083ff216e02740a083ff0bba15dc04a827d010200b40e78c0b17da0fdc7eb818f08861bfc60486eb0e8614b48768f97123206d44c68c07078a05e467e8f910aa224320e7c09d04fa02040a085770bba0ffc1578a39039e316454d8c5719ca3c5c61186ef0dea33a43b282a11c7e124c24a82690b9614cc1d68c5f221a152462843ada06a08d41e28e0d18a9073e04e804702820ffc2bb80ed075a2b046558ee31c561bbc37a83c519d2339c38f814f206a0f542748cb7186e073c1c682a11926124c24a8548875b03b4016804705f2167c3c942af813a09f4016814107fe17742bb852d21da3e5c1e287dd2086122462c427d828209f421e8b4684fb02740a087df087a1f2a04ec141013a177487783cf04fa403c588427d8282177404e90ef079e13e46e98b250aee01341f982c516122c148ae82af164d02760a083ff013a445c582409d82820ffc2ee857704fa02740818511029e374c1e28b25077639141d68b26813b09f40a083ff0bba15dc1dd87d316522c44593818f08fe027478b4425809a0fcc5948b11004e2c9a1ddc52d21da1f6c584819f164a0eec594427d82820ffc2ee8fa904fa10941e783c9164909f613e814107fe17742bb83f3009a10941e283cf1c6e2ca45888b270cfe39bc0c7847f068313b41a0442599de050213ec14107fe17742bb852d084a1f6c5848b2904fa2c4221ec3ff0bba15dc6768261049e0f24062843d1a051f7e3e181408fbb0ffc2ee857705f2397c78e8e03187d0276276809c8fb70f3c7cb47d99a06136c77b47d382821f261ff91168b3f13a41e2814e884b0ffc2ee857721da3e5c29683cf08562baa165c3ff0bba15dc212859f059638623e1c503235d1ec61e387b08f8300bc035845105f21f24656437188121f0c87783e90f8107ce8828e5e8283462c3e98c0b0fb2430c0f98b4707ee0ffc5458a8d17da110c0c78c091c12140c0a0898d06e230023ecc3ff21ba1f4c60581f3008e2fb47eb86ff0dd633b412783c51a162fe23ebcc21226106760ce81dc8fa7430c0f9802f008e1f4c3eb8c5901da357437986eb00ca08846108c788faf07cc0238ce50c1a308c19e8955010230847bd852b2396060c43f47d383e617941ff906f11da1f2a3e8cd9518791f366558fd718ad1f2e5c58b6508a22e223dbc3c9088e1eda0d3c1a71e0918de31b84d08f930f147cb47c7a1da2d223e2c5e520dd07ce3dd81f323162ca20f9c3110f762c94582804d07fe2cac2f287c5164e23b4574860d1622144420e83c50d3609046888dfd0a6607ca2c6c77b0b191f162f2858187fe41ba1bbc52d1dd216041bb47c389f20ffc1da83c521dd1f061e28e448f7f382c65b47bd8c7a11ea3ddc3cf19d90dc6296816306e109f6055812704f91ee663c81d718ed0c461e48cec81f3373418880f88f6f16ec4cc8eb48f6b14444cf40ad82a6096c38680ac84cb099439d46438c02190c8e2442587fe17742bb859f087a340c12f84248f670ffc2ee85770b8e34dc8144425884a47144a78ef48f630fcc1d3807d0e961ebe2b98e448bef17dc86642198cba090c36082250dea0f6c3b282188f570e6c854419d833a07822aaca15141e15544bb458d8cae176c2c645f9805a19742fc8d628f5317947df442b895a10aa3d2cf751c4d122601683f7004a26941108489189514b624582a0813b027437744db8c42145c29644ad8aee0ffc15084ad235d082e10582a08597136c1658ef48b3f0ffc2ee8577022a10f42cf42d18bd63f8a04ec3f70bba33a43a8809d09a209a433f82d08a9315dc1ff85dd1e8e075412f91130a923bdc3108eba8f470fcc4d2412b82fe04ac43d4797965a303c78e8c3a872309641c8458387fe085e1388583193a085c68847959b262c8238ec71d14850cf61ff833c8f2311fc5c540e587fa03923c2c5d511e51dde8678d68886705d42194767805a011c6bb8e6b0dfa04a437888f7184d1d76040814306e507fe0c2832281bf091c18a89a902b60fa476382370032037a05ac1631592187c05a81fe8c3f187c45e43199f76330206fc247015e26a4872831902b60c541f4849304da28147dc823705ce037a27ec5ed09f91d6e6718e768eb30504121865904491d5e81991cc8ea70814654461584be18520c9ce751aed03ce673819301e5189e1fe82ac82a3054437e8ed4815b0b6c691826d0ac2189c83180ad152e088a39dd16f0afa095c67d80911f9608dc0aa919502d236ea2b0c5eb1f42441c2b0854c8e67324c85d8cb68e632cbc58e83ab0ece436a396c5b3163a3394600472b890201343a741c389e2070a102c69504091b3601a917e8b57458c366432f87ee16aa113c32f044d))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac8078d0507c6410c0ea8047043e0a141258218850b323c63a8d0b1b8e0de210fc1bf138a075412d85a104322aec6518e2d19ca056461942198da216e20a2c2130792144400181d50bd608640a28644843317ac1e2803304320e3c061c4af03a6030a10cc5eb19423a8437280c2828b0fe41e2846f028a0674071c1df024a038a109c3c90a22000c1e281d50bd6403c682810907c6329c65a8ce51876084c65781491d0e471c706821d18fa14cc12d81150186051414d42138a2240340ac8eeb0cca047423184cb1979075608181d50432000c10f8511165a293c528824b0bd6403c39491071ffe1b942b48b290c4240840fa8b251c460dfc3248e0f203e03dc59783a30426044c0ef41d5843215f42888003043209541cd85eb201e405c2b481d50c2a3e543498d39061a2cba10fc57d0433086400181031659086610c81031655086628881030aea0fe42d4821f037e08641e48b25009a17546fa85351be21d043a382690de21e3436f84270b6a07a41cd82470526437c10e8d13165e1d142b84219850a086210fc103078a087c142829f80062cb2142c50b082e0fec381909f165615d40df8b2914a22cbc5928093074e07a448a80bf1611087e1e28219964e087c0a4909f00660a1414f8003167a365427585db0ebe08646738b231c9a0d9c586429f80062cea142cb2b006605240e3821f08fe427c2888cdf165e1cc458a84eb0d323e2c584421f8e062ca20fcc5eb1f7907a662881031639073e01a81c68397053444c41c7848214843ad808883771b046878326831b17542c8414f87ee063c1a08fd6825f091c6d9411b81d61172025c187009503e66e681e901f1038e0c28e0881bb0f1c0f940b198460fdc0128d3f1c121bbc78b8afe813b1cfc2f1409782523822025ceb90dfa1c4473681291b61000e025800307923f92025c0030862073c001809501ba00b42f290ed0396012c289829f069a382437783f719d2339c62c8c37012e228c134830b013a07dc659409d839e03740e580030bca43b4025829f012a144c70483f707a200b41a68c590dea1d941e48dbd0f7d012e0e581cf01ba179400183c9005a027405b809501622b045618c590236324c0258cb3046a053c71c8cb709d20cda025cee30dea1d9437986eb0dde33a437b873509ce050c0168047048619742fc83d307b638240c6804b089612a40e381c50686019430b821e8163073c0e58003016203742f290ed079200b4202809d012a0fdc8e0833b023631440a680e301060eec37a82350eca443462f40e3839e000c20291c118a2053423f812f077a011c04e81bb0dee1bbc37986f509ce33a437587651c7e09a43eb85f90cba443422585731f9a317c27480e282370f24705811a8397000c0e780dd0bca43b462b8cab031e0fdc0e5875d1c11072e06e8003039e02c42f290ed0f9a1c0438f86fd0de232ac1fb8abd18ae0f2404e809503760eec11a8cb10236125c64841bb8cd635ea06ec1cf0162000c202809d016e2c4459483c90bca063c8768b27028613b425281d71f921c6c3af81cd03963f54178861101b9046e057812f080a0ef40ad81bb023639e410182a1057a12742e340e38852173434384bf1cf21ef2058c00302ce0272001c5e5000501a61e780ff007610dc28190871ade1c2c07180d48007073c04e81f90aee0ffc19e80031572293c1e38069043a0884554804320d1000e0fc83ff216e073c19e8003164a07e41ff809d18aa0a1405882c509f246ec61983c5055e04a48e38c74850b000c0e7833d07fe41bc189400383f20ffc85b804d067a07e41ff81cf013a0b2c05882c509f246ec1b883c50dde1b9c1578285000600b4685834d18ed000e5938b1100062c22165c581039e07e419e83ad005a01341ff8577059640d40ea83c51c8a1bbc3738d0b0cc63b841268082875b2c9c5888b2909da076a19ec7c903f1076e0a1804d07e60e9c03e818f08fe39bc0ed860a866f11f428f41f9a182073c19e84090a920cdc22186f70dde1bcc37a84e706e21bac3b28b25194a328462a8047075a1f5c64785f907b6425c0fc8ca88887167c61082172262110a2cfcc5b16563b8c656458d878e2c4219bc3370679160e32b84f1126d15262a1833c875b102410b433d839e0cf43dd83ff06260fcc1dd85830fae0eb437b86ef0de6139c67486eb1d7215240c78c57162211fc3d84549809a324c6558b290a921ebc2fc4549878e2ca219ec1cf012a160c1ff833d1f2e144c1e285490b8632922a4d1250a6f0fcc0268e5c853f02041b9875d053d12ae0a1829e88873bc46bd8b148777316c6598cad08862caa1d6cd7b11aa021a19dca9b149e2b042218abc862731546518ca10b4a2c9208dc3130956046a0e7d0c3039e0eb42ee90ef079e0f1404a83bb013a02c41ff803f14c60cec5c38ae9055e0dc45b886e71a150eb613e81ce85bb13bc5c841cf813a179401f8b6505ba150c574804718422dc40e78b7f075a2d541dd8187170e0dc4373871b0a6e07e45c4806f17210eb604e803f18422dc416e85e50a862ba45318a65075a2e1c1b886e71345073e16e809d007e17945b28b8d092a2e240e78b5507762e1c1b8875f229607e45c84495886e072216ec09d007e2d942f283ff171630845b884950a921f6c7cb8ae9078a0b722a4c09d007e2e345bf818f07ee17941ff8b8909da) (q (ReplayFast.packedGroup 6 0x1cc0e1809d202a312a172d01500e507fe1fd83c91f8d070e039809d02e218a41e482350bd6441c372864521de18840e14147828e35a20b8c09d016902fe13481ff1aed01ce04e80bf00e602d60018c5c80e701cc0b88fbb0e8200cc3a483f90e0a35a413486f1228e02fc04e89c505ca02541768c5718b6109c0418c51016a067a176cd2318950b9604e80bf00e63c5c377873f1f763152153c5eb053b441c2be821b849608361ec864480e701cc05f809d162107c61e790ff04520b9473d8a3704b203c20eacd2d08ce12e20e1cc5f0a72316203bc575028101ce05f809d0006317403980bf013a01dc0e1910718c5070e47a83b7189901de1e78003017e027403b82291a2614d446588eb2396156c083c5eb11e501de0ab83cf000602fc04e8077020e070c50485eb146e316c2a088f5043633d462541c388da119c6a08d2d08b610744cc85f50bd614ec46884b91dfa317a039c003017e027462e83cf02e201341f983a7017e027401980b7010201cc2f590f7079a42fc4aa8c5718b23c5c23f82151cd61bbc2a98c23030a0a9c14e4073813a316c04e89c502ae147401980b700e6255462f8c570106338c8634073879e140c66f852b007a08a485c824512da0dfc32d85fd00e505c605f809d18a9055e1e790fa81bb1d4467483f903a902fe0018157009a02fc06e8b2d21ee070a06ec003006639b461d81710916013406e81c38c1a32d206ec50307fa03720b8c003006639b461d804d07e604ec6578ee1004e39ac37b86ef0dea32d40c284e70ee21cfc3b283fd09f212441da84e109ca0f1421f867f077205c41e38b2c82e30ff42a18fc721f601ac0e18cbc817f00cc0ab8e6d009a0fcc09d8171007207c41e790fb041a0bb42f583171dc2009c73586ef186e2b140c28ce919e209a41f291070c8a02fc69943178c1a32aa176c0331cda01341f9813b1aba183473586ef195630dc659818519d21ccc0a38cf0841b43dc0b841f1806639b40268039013a02541e790f721f60f342f5806b0c1a30dc65b80b50126324a0b8c03302ae39b4026809d012a07c45848a51149e0834245860d16520ff407282f105da2cac6ae86f70dde02d43138dab09ce084458e8d3d078a090c0b842f1885e4542106c0331cda2c2402683f30276027459384251dc20ff427c84911cd61bbc0c2873f05e107c6751815783e23284281820d02ae2c92106c003194e0f3c87b90fb0ea6328a0abc1f11942000c65383f91572027404a804702ae30cc05a8c8f041a3294151860d1945083602381f11942000c6538e2b012618341e28ca9061e1aea0f8c003194e0fe409d80331dc2083437786f5186633a43b28317194a15d43198ca303e22c946b48d7704d2061419186d483e313e41e7854319be174c7d281f10c590c5e2f5857d0c8a03943298fd519450bc6270843f0a6a0ee2176c32d0af50b8e3108538858b175c6ef428b87f23a546b442858a6a14da0eac4ed08fe063c31985b11d95055e09d80330d51051e1348322828b16ec3418f5d080502fe2f98601063a12da04ec28500060a2c65a8511028a0a2c05f800303aa00cc1fb8157133e330c1e388c7013a04940a3819d0736327a04ec3f71c12020c263809d0ddd055e0ea80030516051484f81f919ca0fdc28881491e2e382437786f50e7e1d940ab899f1992178c1e383e682af13ac6ca846110fa311c0ab8c9485170b1414542cb8be60b8a162c1d507f23c5c3778ce91ad209a437a8765029238240c282850a220514031909f083a337c2e982c50aea358c16586a719250b2e6f6839b048e077c14987291ac10b160a28511083a07e4035428b87f202fc288814503aa0a2c6b4826903f2337c4cf82c5198237b48a38c88858b14440ea80bf04d2051466f841d133e174c84f82850aea23d46f682bd991a32044d78c8685171bfc3a186fd0de202fc288814503aa00cc84f81f9133e0c642138083033e0d9c7dd8c9a850b0514381421987f215d42948e08823b0bb485540bf817e1444001814503aa427c36381f91f1e337c4cf8ca3196a32dc035856f078e024c63c8df10516324a05fc511000605140ea80b707ee086424581591dd602cc217909f0d8e07e46d1899f023a01ac7bb888b030a35dc70486fd0dfe051c378874311ee02fc3188ab315aa0c5c55540bf817e0f1c2f188d3098a231a05fc0bf0bbd08660ea8ce50006051461d8511213e1b1c0fc899f187a174c61c89b1186505c61fe8fe3090a3a5c15085d302e105162888144842715d42ea89ae828b06fc4e282130432087c1428145078a075401982af195e325c65c865d1e2e090c1e48e870dee329c2738e0d0aa2152c2ca42af878a121c1e486d719410a1610f8219028a0f140ea8285090e0fe41cd83c50792329455d862d1d0e382410e818504d643e47c44285878a07546578f170792471c74386ef194e31f410e8ce907e642ba10fc3ff084508661e281d5016e04940a4819f0c1e0e6c0ce912107f20fdc0018ccc84270f1405b8213024a067c0a38eeb1d3642941e48465192e177c0ec8535030a14da109c213028a0f140ea8063006602dc74d8cb90792020c65386ef0de20fcc1088dd9196a05bc0ac872d1875084e0a283c503aa00cc24383c907f232943168e870106087437786f119d237646b4816f02b209a4352414584260f2428883c5028a) (ReplayFast.packedGroup 6 0x436c60f850f033905be013809d00aa23d460640db97fa451c60a40ad805a011c02a86e90dfa036a04ec097000e015404e8c37152e2f8c2f580ad0c560dbc61185a5186902b62f5835b220e092c14b409d800e009c1fc809d0f3209a4153409d800e00b401383f9013a020c3778ce91ad209a411d85eb0afa0834883409d813a17ac2ae409d80aa02b42f586451c7a188404e8c01047a2fe204ec55f0476001c3b4809d02de324c08dc11b192105be0a6823d18ed046e2d28c50815b157c0928055015a2a3430785eb1c7a140c71640ad800e009c1fc8d2304d235a437f87430abe025c3b48561015a08d47dd831281af188c06b410b986e1da46554097800e075445b86fd0de200b47bc819102de046c085802707f202540f1829f01a20a7404b8c50853b00b40858f79116e1bf4378829f0e021dbc3888483032204d42d9829d0222316c63d806b061625a485c8cbb07c6372a14fc28119221b0465641e3800e075445b87010ede1bfc3a186fd0e221bc40168f7902de046c013809503c60b7c7dd829e85bf0a2c176429f991e315409a829d207e468463a41e38bd614440688dd31f7632820eac16f0236001c0168027012a324c0ea86ef0e7e078c28880d1195617bc7dd8cb3061e34120f1c007004e046c0ea86ef19d20fe46bb810b012a144a0eac563192505be08d810b000e009c1fc8055012a05bc0da81d519262fc409a81871c110756085808102f2015460088b70dfa1c442418191005a04d43d2811106620cac192890f120e0b7c484416f8236001c016802707f201540b788b703223de437f874303aa04d470441d5980a3eec7c98c0282df046c003802700aa324c09a802d01061444377816f0e7e307c0cecfbb0bda374c60a416f8dee1bbc273873f21b63eec60d81ff1829046e003802d008e009c1fc805502de1bbc3798ce90dd635a445b8d770ada09a40c2819d17e2091c288839b0526046c0ef419d800e009c0b786ef19d215b445b862b18b105be0858007004e0fe402a809503c6140c14f8317073605bc6b9819d03ba04141e28f5b213e26641c481d509b2304218bc29f00aa2fb43308006853f078c2818007005a009c2d484370a0a1514315864d0ce227ac04a810b036a001c023802718b2317c2898c5b0d0215d43ea8ec283c70a7c003802d22f6042c01385a9010232ac55e8abf116e1bfc38087430ede3eec65083c907f623241768cad11ee020c63b8fef03c60dca176c3c903f208d462b896919610a7e003802d22f60154604429d847a04d428d421588fe4002003c215004e0fe414e857501622ca4592829f000e03747c98b26800f01f400080071cde3b0c37e8b090e9a1da4833429f842a02c459283c9053a009c04a8b1101fa144459480d12222427c3988b26853b08540138b2b16522c941e4829d03f22c4214ec235165e1a041fc818f09de0a2c593847f01ba13440008eb6842b0854595804d074e009c03e857501622ca414e8b111d8639bc58486fd0ed2419c046429d81622ca40138575009a0e9c14e8b270ed23b0c584429d81fa14442ba807d1fa61dec88887151639085610a87010ede02c40138b29053a2c442f583ad0ed22c244b485e9165d0a7610a86ff0e86009c0fc83c50b71085601385eb009a0fe404d8269053902c602a8b04813b02bc0a98e410e1a19da013c003004e32bc14f800300e61da465a8c3b07ee22dc0c886fd0de2027464b8f41026a32e428d857d047608f42f585a3233e31f204ec76918762b345688503086e05d42a289ab1dce07ac3d38e511c1204a462e407380aa303a013c00300aa303c14f800300e60274058804707ee00b4013847f016a32e461d80fd042a31f4021841f1bf2325c214814d07d908560a988f70dde33a48028fc081630a7c023809d07ee00b40138073000602c424c80b5159a02b461d40b1808e0fdc0168027016a30ec63e815303f2400c1e28185069d02760018cb480e70a7c001802d008e085465a405580e63e4c04e800300aa2cb400180b105da35743778ce900e60f24341804519ce0f5427c809d0276015401983f91cd61a7458442ed813a000c058805500660bb45938b2901bb3b8406e86ee85db027403983c9000602c402a83fb00662cd423b8b3885cb17ac877409d80e63e1404e41d7879216ec22383fb077a17fc0e190ab1efe35d4238411d879216ec1fd83bd05de17b408e409d800602740018cb50006011c30680b080ab000c0398f9300e6015475981d7062e0c8c1768cac83af01cc7598317016201cc80380331dc21bdc273807307960fec7f0843f03ae3acc172831d0f710c8e8038072863b01cc7598cb30482055c36e431780e602c47f0843f07960fec65a81d7195d0bb62ba8073079233d42ea8ecf18ed070e75483be813b01cc1fd80b1013a07fc0e1428b8bd643b204ec04707f204ec039809d012a3574704860d0dee06142898f9309ce0a2c655871504d20c8c64941c38f8232ca0b8c4ef06d102c6058817105da01cc1e4809d016e07fc62d85d518b23e4c58884f918ae255478b878f043102c6039809d03fe316c0e1817105da0c5c1fc809d006602dc2ea831d161e313c023814901623c5c7d28e6b0dde31240a3c18519d2051a18ec1710baa0bb418b83f9013a00cc05b8b1118ae25540588f171f4a1bbc6288ce90eed0c5e7c9807285db))) (q (q (ReplayFast.packedGroup 6 0x27405891a7161102c604b809d00a215d405683f9000201f4058862b161207a424087188163000458840ad800202c204ec0970002015458280510002001c2ba91010baa358c58e409780022caa039c09700e600b40288001000e13e404e8d190c5630bc03582af08390276000800709f201cc02883f918b6167c0a186ef1c121cfc0c28187187246fc7dd8ca4812f01cc02a8c0c80e700b402883f90002001c02a808100e613ec16d8097023e2a3447a8d9f07362fe409981e504d638247f790a2812f01cc315802d0002001c261807307d6020c377873f0dee1e3402883f91c12061427d8575055e17542f78fbb1bde323a039c073012e027402884ab005a0d343778ce90dee1e342738001000e13e405680bf218e1b342eb851d1ee6032463a409d80a20fe4016834d0dde33a46b484ab0e7e1bdc3c684e70002001c27c83fd0aea011c03e80d3074e41e47998481087e027461440d38002001c27c8051017e436c2eb8c8f01930f2410c40bf8002001c1fe8051019215b462a80bf18bd03261fe8c33187a02fe1e484fc812f000400384f92202025c02883f91c1200b404186ef0002001c0c291bf0daa02b68a78050813b16bc7d24097a202050c12640738002001c27c83fd005a01540398321048e025c24881a7062a35e404e89c5015a1bf4378808311ee04940f18be9024209b41118dab002e196a056c05107f202fc6b4409d80a20fe40a18ee31c12051c377409780a215d402a80d3234e2f8a039c05100aa0f7460040518006000400384f907fa01cc56680510792111c0e18601133201c61e4868300be0ff41de844709f203bc26f83890d1a42ac73c8d6680a3329c000800709f20144038802d1cda0ff402a8c0f18761da42488caf1dc63d44377405180a201c60008b2c80a302d4000800709f200b40238acb07fa130c02a8d0519722b3c6078fb11a3203f43158caf1876325c1f5848122f6197412186f70de61bd437884e70dd61d942fc84a907a610a405683c5078e3f14653404b87920512000c00300aa0f3c08181570002140c0138f8f181e01546058bed040a3042000c103079e000c02a800100960144759816707f63f8460e91c317e50146000800300aa303c0008003194e446c025800102ae040c001805118ba32e463e8cbd02860904290858280a3134c11683cf1a8e014407f80710096000408185eb0a8610742748003012e2a942d5409783b632d2025c001000632ba000c0550002012c1e7809718262b5c88d80ff1a8e134c640807100a208b447a85ab1981025e0b39007202a306447a8bfa809700040018055181214d41d781572236134c6898cb118ee176447a88f30bd632b2000d0f700aa0004605800102ae000c88d84d302ce344c65b8c7919461b342ec8535020e32ca000c001020601540258bed020600040b38c548003055c02a80dd000200d404b8c11223631fa04bc3f9031e39bc68a821480970ebc23f8157079e000c01c80550a6a025c06f814301ba063c025809d0c1600d461e81d30476304463f8ad501ae032444040df82ae040c62f409d809a055c1e7814301ba063c753860b006a03ac11d8c7f00e20e4a04bc535075e055c00185d909d6027406f814301ba063c04b860b005644b411d915681bf040c069c05517d9027627585d90a6a0ebc0ab800309a6344c04bc68111e6238447c84110ac9009e26983cf0a0610dc843841d13321b2c25c4007813a025c07080df0ed2308c21b8499000e009c0b783f9012a042c54a8501152e38243b381250b8a079415d906301a63fbc07a822281bf0274003802702de038404b802d01c6037c08d85ef000e038c0b780e1013a025c06f811b048635ec3778ce90f99037e0168047012a054c06f834d1869054e04a86ef19d2037c19740e3800e009c0b780e1012e00b40718c930bde042a071c097186e067404ec02702de15d4070809d000e00b41fc80950a2203f40a9862b01a2324407182430baa0d1c6b2415382a6038407e851102de001c016802707f218ac071873282a7126407080fd0a2205bc04e8097000e009c1fc85a90c56038c33c8153024a053424f81e1193216f483a84eb0ad5054e28880fd01c600b47048083030a1bd4801876502a61f42071c3a301c60f7a0cec09501be03820b7c0e1013a025c003802d004e0fe40358c390ed20eec65685110c56107464a814d055d038604e8055181a038416d851102de025c003802700aa01f44cf819d181607f4603419d97c6302c6048c0702b2084c608870f17f1047e2f78c0081c3027402a8c0d012e01545f1819d000e009c0b7804707f201540708d7b0f321bdc37786f104d2139c6748e6f03aa2a045418be9015a436c122896d078a2fd41f1850f0d8503860ce8007004e05bc01683f900aa025411d824303aa1bf43788083024a157c0f1826d023e2fa45f58f8b062a038208fc05502de08ec1218007005a009c1fc819d03aa1bf437880830abe078c1368125012a169460083150c3e2fec7c580e187d2047c070812083c704944568bf717d62a2469581e512da140c16585851a7a3b9a0eac04700aa35a46bb8e6f04d2061437d419d800e009c0b7809707f2015404a8be717e22ff40ce82431926416c30f8269182e46ac6b4419d80aa001c013816f17fa025c5f383f91af61e6437b86ef04d2139c39f905b1926) (ReplayFast.packedGroup 6 0x3bc65c8c0f0a5631f41108521055608fc4d040ef8492002206fc003192d0136004826500062cb406f87b501de03cc5958535009a11fc1fb800900fa15d42ea874f011a0f143c385b50d0205ac84f8c9881e700240b58b1e81df037c3da8b2500120594582804d07ee01f40a58b2b0a6a11fc2ba85d50cba41e4046875f0e821e1c253913d0771037e0288b28816b0994004409b82d60022012c0b5004a008c004824f01360f2403b409b8012093c01280b50046000c87d8f6d18b2026c1fd85650aea162462f91cb0a561a0442d814081370024127807796221aac62a402598b607fc62a8077016a000c0048499007e093c4af826119f217ac5f68019189631647dd85350e921c1448e8f37004a364c62882ab0dca15f488382370c8a386c1648e211a66278c28784c913b101de0118b1080bf0e9c62a40239d62002601180ef0012040c0018001170e2e3c5b28eb31fc20fe45c5843f09da063c267876d02ae40543be8b912322431a011c3af01de00241e780030002055c5c880230a3a464488d8cf503e2014c2a04023800201f4077809f0aea0e9c004810316ca0fcc06e8b550a6a17540268077218e2e2c3bd83fd09f21cfc3b584910689002600480ef013e15d41fc80f3008e000403e805f02120f245c5847f01be1d3437e809b1cde09a45b28511213e107466f8b911bda008a06fc00100122e2c02f81090792027c07785d501be2e4428785ed213e210c2768b6481bf00040048b8b08fe027c07980ef00061a5432b868109d6053c06f851116c904260008b8680bf002404f80f301de000403e87911f9d0026077809f0aea03cc0008a63000612641fe84f90012124403885d5170e14d41e3805f0a5d01c624884f907fa0f2422391bf0386137c0d6807080130144004809e820f3eec5c3409f8002027a07ac74b0e9a1e7c3c38586804713ac0778023000214ac8c9883d00ed0026077800116ca00245aa40f380022ba2077c02301c700045c640df909e34d442440dd89023a948a540d98bce15f412a8df280470004011809f80062e3a011c5eb220e092c32286210046199c04f835b1c96097205cc3c70a6d027e0008023046a055c7a980b90afa03942f58645220e188412583f903ea09a406c83c501ba063c04f86ff0e8616e45c340dd80023d4c1fc8aef172a11547dd40d9a1f6008a06bc4450e4902e62f586450046035c8838621049615f40008157046a2b8c5b380b904d207d205cc0d91f75008e06b85eb0c8a194c125857d220e18848b183f90002037c23f80dd03ee08dc134802303d6038c05c8a5d16de1d5c850868109d62d9c0c284d11a2a3cda05cc02308fe0fe4276818f01de02e410a40ef800201f453b875720662e6409083a71e6e049413a40e388fe0fe4000802501c602e410a8b5f025a03cc8a140b981721dca071c00116de308c275854e81bb037c2d4824b0bd6441c32280d701ba155c3108499000202540708025036a03bc0718b6e81df17ac32291070c421264324867706a2038404a80d7049603740da80df004a16a42ab80010dca038c5af81ff025a2e6429a890a81c71a042ec894a81bf00042f591070496191406b80dd174e2dac31085a909321b940ff85d9172a14d406f902101c3192418a867681bf000404a81b50d7a252206ec6210afa16a424c8001012a0ff415680e509f243bc33b902106920e0c06e830d172103766a084571aa6138a06bc5a909320254069c0bf0193403c2f58645220e1884125857d0a2240840fa810906fe192433b813907360d440ee8f5b03c102fe807824b0afa1ca42f58645220e18848b190df0e1a0e8c369851504da18c407b90211376077a005c57505890026004800b07f202fc004c4810aea0fe40a8827300121c5c7cf40bf8022381a05cc7051d9502c607682a9017102b60b58c94813b0ff427d83c9088e374c4cc8de509be068c08e4097820a35c2038c60100e2075a02ec00100062e3c1e283c9170e37c42b782691bda2dc2028c4fb0006000403e83fd020601445c78ae9008e403c5c685750e060f141e48b870baa1d3c297847d090219fc272819916a9014608183fd00a2000c85a87030f6a0f1402e8265093201ac03980870902025c607816b049e1ac464b852b18fa19e4155865d0a4208844ef8fb31309025e03e8fcf02d6093c6478c750027197411f8012810f30ec619824f0ade309a039c07d165a2c243958b2480bb0554790835280a3000400180511a3213ec03e810302ca2ba45aa8481201e2e344cf80559f9e2e1a028c165171d010e1e485ba800f0f241724001808600044af80068087010c02a8001000e014402e8c0d00e601ac62d90ed21de103c65283c5050901ce7d88c0c80bb010c02e8001000e12146dc86530e4e049424a80730486021c041802d1639021e021805d0002001c2428727024a36e43298073048612543778f8f0002001c1e283c90422323a039c0510aea021c37b84e703190176056802d0002001c021848509ea0ff46bc805107f2015454586271b560a8469e8ee7024a382404181850dde05dc39f8fbb180d010e0398cad0002001c27c83fd00e601442d4807d0aea025c55e8abf164e175447a8c770086017465086b51f9e14bc29a847d00bf19fc76b853680bb0f2434185bb00be017470f864e812f0154604807380e6014404b85750002)) (q (ReplayFast.packedGroup 6 0x34cc155850f13b224fc26489e2806f03cc0018041007e002401b81030f6a01846678c1919962ccc18c87410e220924048812502aa1ce462140618082375c01bccb3008200fc009800900c2319c60c818f006e014459982f91fae0f1437e870121f61c4438f8cd11d5a1a8c6218d931929018603083cf1656010401f8061078a316c009803105f23032030c50300d61072028ceb10083038c0018009000201045cf85eb12be3ffc5cd805115da0f3c0ab8fc71742092c70e901b03a60b8a028c041001200042f58fff1726000c5cf91470025010600185eb0026000428183cd21da01043b4848b00a22bc45cb8b4d006201845b6807307fa0b441e281f280e700040018af116da03b45d283c719d50186538848b0a0607b40fc8d051dd605641f18465032e02cc0f0839f220e092c394844105d10146020848b0a060004531805107fa0394178869e80a317ac8768001170e17ac1e68003002600048a38aef0dca092c2f48557203e2bca020c00114c617ac87683cd0a06000c00981ed012a01441e2807900c201cc807815d0081018600981ed0bd6140c0008a6300a201e41e290ed079a0254030900f02ba01f40008b9515d62d5c5c082530f8d01f600085b9228e1d04573813115c22b7c57787110e7101e68228441066501ce0008af1172e2d745b680310911018602883c5000217ac1e690ed0a06004c03982a300c101ce571914716cd01860008f53000617a40f6855907f2000435e80990dfe1bac685807880a300042f590ed079a140c001801303f20b9420a83e107c6410c028843702f2010425e8da71a6a01e40398061228e04f2039c00116d62d0c611825316c501462f58503082a0f8c82183e103f20f3417290ed0006004c6f18ed1024a01cc0284079812a06d40008ae315de2bcc35e891080e7000457480618002451c5b38b951702159c5cc405180022bc45d28b6d170a159c5d5404180022e145788b4d16ba094c5d240298a0e0f02009c013049e00045c6800900022e240208001012a17ac1e690ed149600a2020c0030002014404a806314e617ac876802984b615f40f28fd90c8a1ca4362865f008200a2028c06300060a8c7d08e2103ca09442be8001012a17ac88385e90c8a1ca40ff835906d6197c02088af0053148c12888b303ca01e469e8fab0052035c030401380fa004a015c48509f20ff438190b502da46b435c844f08ca18743574013801200040098b7916ee2dd40018b7b00562d842f583cd21da2b945b9889d1fad00ae000810315ca011c0018b7b00122dd428185eb1a0a07e47c983e3078a2dcc6fa87490e0a00ac79b82690436441a015c00900022dd40c2819116a20564775846503b1004e63d800300120254009835501a6313a009cc79037e004c72c812519f200ac2f582611e56000c0048095031e008c58c8b170a0622240b08d050ad22c6c3aa81b50e5e136c27780b48047011c17c80ed078a43ac3c940139cb204942f582611e5600fc0048a87150a2ff45fd8b010a0622241998edf17fe31c42b38be88013002401f824f00462fe402880230012093c009807308a231e403ec95f18f501ce1278b151e5631ea028c0230012093c03990f7162a0144004803f049e008c03984f9133e2fe40098ea318e901ce0118009049e00fc5fc8073002611440118009049e014403e80df18e2417458a8efb18e9037e0118009049e3e6c58a40738012093c63c802381be01cc01180f389f201ac7df402380e6008c06f8cb280e703cc011800900a2004c2ea852100e600fc65b8c0b218e1cdc3bf8c930eca364c8a58c3680e7148406f8009049e14ac079803f09f243dc0398109160901ce0048f6d078a13e44cf90f70a4201442ea80df049e14ac07980030026042459780730e6e364c58e4109933e0144009914711be13c465440f38046037c004824f00a217b48e4852b0b320c6a011c0df001200fc028801308fe13b401184511fae1c14606827301e6143c3d64023801200fc01180ef9d622c12011c01309da037c004824f00a2008c28785ed02ae14ac36d402381de008c59740ef802604fc0c7847f01be01441fc8009042a1db43b08dbd1d622caa06fc00900a2000c795895f04c217ac7ff80df0ad2168c2d3850f23ae074c07780f3164a407c59740f388fe002401f8051002611440a78681182103be009800904c2037c2b4803f0bd6406c7e3846b0b4e093c2bc861b0006257c28785a323ae3ffc02880ef01b603b443a887310ee1a5c65b40df801217ac7ff8cf900323964130895f049e00fc02883f90006004c24c91070dca38cc2be82371c3609a471189bb06a234cc28790fb078a037c07784a301b503be004895f1e562ca206fc051002613b40c780b5928625142d68940813715d42ea852e80a3002400180511d622cb2028c0b5016e014427c801300c6000c7b6899f078a1e5c04d8ca6816b000c004803f181d0146004803f00a102b629087368137004c1fe84f9092207ca028c0030026303c2288cb4804b07bc01284de809b3ecc16082f505350096247864b0541004e011802500a21ed402680b501be004c652800902ca3eec3a08711181a32cc056800902961ce435b8c388027037c02687b500a2026c004824f00fa03bc6518c8f18ea11fc00940ef8ade45047e740df801205ac02680b500120594001824f01be) (ReplayFast.packedGroup 6 0x9b444680e1022e194439d8f2b0132036c03280ed1bc1030601f80b9028e052c0a28eb10aea02640068d93018201f427c899f0281030607281bf098613b42808c2d008e06d43e7850f01510036056814b1d6205140a3809901da04fc11f82ab001a01f48e480a922664342006cf9d0ebe1d8c00687090181052e12780e11d6202642b780650f6a036a0a2c145028f093c07041459d6202640098f93028315bc032413d82f6407a008c4bb06ba12e2006c011001a3a4a09cc63d074104ce7dd806481fb050c0a480db01fa02e2098c40d04de06f43c5879b014e007c19f412389da3ab40c48602821f00441eb810e8243016c3c44001800218ba08fc001141904760008a7c823700045eb410980022f4a083c001179504160008bbc81e7000453d40ef80022eba072c0011765038e0008bb481c300045e040df80022efa06dc0011771035e0008b3e817300045d640b580022ec2059c00117b502b60008bc2815300045e7409f80022f3204cc00115e902560008bd0812300045dd408780022bda03ec001179101e60008bd880e700045ee406580022f12030c00117a901760008bb680a300045ef404d80022bea023c68107ea13bc6c740418ba2390c39080a8807b04140ef81d90732060201bc01d002a033a018c00120f22f12012c5eb079e446c67a8229007a096c00f83910456392200bcb27009e004e0008bc68013007c85e40058b52130c27782ce800718c426c4001800600040048005002e10dc2818f25049e24b47c98031004a3d8c0098b28804b0924000401780023ac40048503000200247748009000200fc792824f1f2600dc6eb8013802616242958003000a16646498095036a009400b86ed111e237c0e28870802f000c00b80051156036c751858a806f000c0028b28804b000c0028c58800700240008003012a13cc24283fd21ee00ac792824f125a3efc8e48f8f004611242278e97056233fc1248025119e27240d98385099900c67588000804b33748cd8230804700941504001800a00045c590f70046002400b801300060004574848d01361afc05c40238002000c004804b170d005e04f8005000632d40048173000624b487b802b1f1e0f140304009800600246578037000a002400b80231d622cc2011d0f70045005e00b800500c600c40118c92806300c400b800500260024020824f007e321c60b823f01da0e92020c063004500c600280090062040c87b8c648063093c00280130012008c6328b31190e1ed42b78cbe8047093c27c899f008200240118c81002600243564017802e3e6c0028009049e05ac6278c6516263db41e4804c802f3e6c6c980050026000c004801718822c2c27c899f010d005e0048b27011600140048c0919563f0c78e4005800a00c404f801709860024000809517121da40688b5516ca3f5c37f87010e861dbc4b48b910bda43b40834017802e00c601f8004802f00240008b8900022ba40138005806200144968005008e142401885ed083a0f1487a83fb07c2093c0ab801700a2004c03b806080a305b428684651e0d005e01880050026162412780470a1214ac0ab85ed083a0f1400b84c3012a06fc0c781b5111e0df41b0404780a2011c00280310006093c2818c7f1896081463e405180ba07b402380050062004c28190ed079a24b420e83c500c20144102807680c3000c3cb8c5c80bb011c0028031002e174c792805d0026000c62e8cbd015a325a02ec031000a004c0f680470a063e4c02882051d6201da028c01319523ac42b78b2e808f00146eb8030800b00c4004824f008e00148ea8c77009b000c0048caf0047004c004856f1941001600b80470062008c261824f0026000c2c48009000a322c3678c4f0aea1ed415e40058026000c00482210a4201340308cd302d6176c0028c9e809b004c2908221001215bc2ea804d0f6a315a026c01300123184662816b1936001632c8004808f00c4758804180122c9a011c041004600240ab8b26804701042f68031002e00bc4ae8022808300c4127801700120104023802f01da3f5c37f86eb00ca25743c984ef04423232020c017006201041278013000600246458cd3166a3e6c64f85db015901067588031049e005c1fb801300122cdc58b81710bae148458587370f2900de0048001171100c6000803100122e22018c0010062055c2f68037213e3c0c1f18ae900ba004a01bc031002e055c87d8001078a2ba401782f9008100c60018001171e00c40008ae9006e3e4c009800104262e1a020c00116c900de0008b908063140c001800102062e3c5c8820516c9005e0048c09002e093c5fc80130006303c7c98c070ade03ba00bc001168d004e00b80370082004c0f6867b04ae15f467d8091123608dc0b081691c1d005e00b800900a22c9a00bc00300e6013400b80091812004c0188037008239642f58125004501ce01f8040802f01cc03c803705ca01cc03c83f9009a00dc0208009007e098472c85eb19f23f1c20e90fb217e305c09280170e5e406c27480ed0c421a140c98c41030a03840914079806e004c00483c912be451c65f4073801232ba026c0370082004c0f6804d0e760186004800318d1013601b8041002607b4004873b0afa095c2d481ed007e39642f5910719fe257c5f786451ffe386c1ac891b046e31946308e2306a20c7c29a8c53009a)))) (q (q (ReplayFast.packedGroup 6 0x13244b1405d820e013412f85eb002e027c06e80d7000e0fd423f807b01b21b9488386450c4214e40ff81f900c2037c1d38fbb028613b44b18740809b02b404f80dd020e025402680bf01ae005c02e86ef0e7e3eec11a806480bb3b8c838805c809b02540838007002e037406b80ad0bce0944459854d0ca611fc016814d023a14940268e14812b02a400380dd01ae005c05684eb08fe00b428f4007820e02540ff8006812b01f400b80dd01ae027c0058fbb0e821bc477180da800f001c04a40dd8032021c04f40c9807e035a062c5091eb1026620087c4811f472420081bd0bca09e420d80a71fa2137446d407980fe0372004c0090f3501ce20082a0800f001c032400d82060262005c00d201e040c005402987e20db2006d00f09fe068401480d70f520032014c1a1201e00b401480730932130c05683eb020e17bc32e809f0bca023c072873d00f202a2047d00f0342041c0148051037501ce0d084c3011e01cc2188064811f00a40d084ff073610e4807816b01ae0394240810700f63f3c04f85e5215100a601485ed216902361fe848508c6115c35784b8805700b4005402987fa023424282c30056023c27f83fd090a35e46d582a3034202cc7d88029020e02a405c8093015900ae0d0802a811f0ff424282c3011d00ae01580d6811f068404f408d8342004a045cc9b193e15bc639402180b61e847b8864101ce008201ec50b1a99005e04780170017031404c9179011e0264005808b160a0464584808d165200f45888ead19ce1d7c09380c522ee2cac5938d95019100f604c80c5006b10047d4400b82322c24595808f018a0234594800b165a02645288a4f15d2044401a8b111fd209fc08b8b050ef20614288803c806b2cac57480350223002c59682410d3500d6574808d1652046458481290312120c047800b165a02646c28b15006a02243778ce702220c2c0974119811e002c7bd8b2c811f002c0478b2c822f0e646ac40c580161794596408d8132002c0468b2c811f046404c408d84f6031200bc09900162cb42bb85dd080209ec71782550fb2172a005c5a9013210040de800b011a404459580170bda062c2a08b250a6a1e1200bc099011e1e2c00b408f813206840054017964a0fc41d380990b52002c04680cb161201fc5979011165615d4200811f1622037400b8fe7090a3e3c011801b078a10fc22788cf1d2e12ec1d9845908ae1d1c3c685b704d2338400e801509b20a3c1ae81c1011e03540bc40cb96b20e0c216408d8132100400584ff21c6045a005c09908021e6c0058b11165202642d4840100b62c94046841b03a2264c2b28b2f01431a0427785351441023604c90fd0a1e0234595807b0132016c59283a700162c445948b2f0a06005c23f8e930ebe425a046c01f217a0262005c09900162cac2f580a080172ca404c85a9080214448bb81d11e52159459783c501ea005c81b8b0900fe120c04c840101960294134800b0f0e3e4c0468b2481970264022805b019503d634085d30aea0fd424c847f09d6195c426884f145a03d45f08a1c822f045c2818016822f13e408b411f8362412a08bcb090902045c5748b11025201fc2748b2907ea06242878b2f042a1db43b08711212e0eac0878b2b163a17ac12f8962822f2c2458884f9165200fc58280470193143c59740c58802029c0d58130816f143c0e840b385de37ec01cc0390c120b6407982791dfe14fc01c80f304f20bbc30282d70b920314347403985de00e48bb80f28073143c16b86050d262b0456989c50a06143c28884e905de0b5c1668acd00722af43408a4f08fe02dc5318143005a02cc70a88870cae25644598ac6816f0bbc127803f15522a2c7ff80ed1bc22ae2059c143005a385446286b311fd014602684e91312014204ec12501fa0782028c04d09d2108c02840798bb6308408f852b146a1eac33c4051809a13a4682805101ae00360b5813f020e003404f4051815213ac028807380fa02740324051815201342748d05020601ec083809f0132175c2ba802d1f9e0f1c2f785350e0e032424080ad04d208ec31d80e4809b126420083ff00e6034c05b840107fe0fec0398079013e11fc059806100a2040c060804d01ae038e03d8fce816711fc04380d700f6055c083809180ca3f3c04c40878182041a03cc40107fa01f2039c40107fa038c1ff83fb016e01cc059807901ae024404a815722a6021a071c40109da036a064c5750cae175c03d90d1044a1dec24d9078816f13ac1fe83ff080202cc05b80d700f300640608078816f0ff4275840109e20244081808707fe02cc34a8499005a02dc24080e3019201e42eb8fa506ce324a064c695019102de20083fb012a0ffc0598695093202dc0648078816f01ec0818fcf010d02d67778693070e029a00cc0190aee02d4152843c816b048c0df8e59022e006405a80b7095a05f2091c0190bba0bac00c85dd085600641ff85dd02460ac48c74123803217748c78117003217741ff8d331f6e036a08bd16f01b6045c00c85dd04ce3bdc3368d0322de0ffc2bb82a11e8e0a940af90330a2e1eca08bc0190bba15dc21a80130032124c09181170169048e7958098822f0394091807c8033006404f40b5816a045c21e413f807e02e208bc493016b006401f80b4803300fc05c824f0bd6191472c8cf9003209842be82370466) (q (ReplayFast.packedGroup 6 0x29c00f8185035606547a28c95008213a4281850f173a319c6688045071a333c82986e106310106000826f08021e6c00f82cb014e06540d5878b008e009c0de803d0a8202d4028804100d641ba020cccb1982319c66780a119a100f600084010f36007c7a2826f014e06ac3c58027005206f42f28d110082026401e853f1b3604e2023c001016610040178027005206f424c826f0f361e2c053801f03563d1402385e50ba23444020803d072a14fc31e850f0b39011e000826f08021e6c00f82cb1e8a029c0ca81ab09ae00bc0138029016a018c28780651752011c63740658002143c3c58401037a150413780a7093202cc03282e900d2420c17e830100e225c414a852a80e30004200879b002a104c1478a3712ca14aa034c0010a1e19e41378209060a01ac14c40658cf20b543188f310411018e2c7805280c30004200802f037a02cc01482e90f36007c7a2826f014e065400a84d7004e0a44147908305fe0c0482f82310a56044c489803705e5014e8bb800080a30744000404b85d20e5431e8e24808f0004274804f002e3b8c37a871f0de61bac0a18401014e06140e6838b00d6000477f804f002e00b414c821d19fa3292022c001080206f42f28d5104f2029c7e8853f0c0215fc7fe4043800213e4065403f84460a5201dc015003a056c15a40398b262e92019c3c7205d00c61798183096900be0008057034a028a015c5d90bb631b2014c001080209dc0d480a6804f226c000402586c60c2200cc4d70001004e03b8c5c801b002c62d8c5718aa163401440078002102c871400584de0006002800d0002001c009801901ae446c04f802f039e0382009c00d0192041c0028001000e02cc2f58543004a01f2000c0270026041c05485db005e00ac2908000805f003401f80d7000a050c0a680db0c5602b2015c00d007e035c2f2802b03da0002015c005002600bc08384990a56038451a892b048219e41b289be804f257c13e40138a1e356c0028157000d00160068013000a002c06840058026009c015809f006201840024031801a10dc0ab85ed002e43b40838ed10cca01941f48115228e0382002c02b013e041c28185eb01b602a403e85d9000900ae3e18106804f004c013802b013e00c42f290ed079a019400b8917000100ae01882410002027a013c013006201ec006802702ea1c9c23e802b1f260242015c00d0a06151433784370392031401d80ff00ea01a2013c013006200343b484370a0600e401986531d2e130409280270aea1624015807d01b601740724039848602b2019c031010200343b480330f061be42df40338aea0632018c0c90019006601f800d801a006400b400d801a018c8c58042805f01140834019a1ee0036006802f00fa00c401c801900ca11fc05c811d0066052402381070096040c1e780db09da226407c80ac8097019405c814908fe00cc023810707fe005c02580db0bca014410b88990159012e0238107029200cc23f84ed1da638541e286571c1602a2023ccef235e0f3c2888017237a036a022c657015100c6188800c805f00bc009401991da035a006c02f002601f401c800700c602e4006809f01b600c406b8019010d00c600381570152027c23f807b004a041c2ba90970bae02f43af8241006240540704025800e055c05483cf013e04742f59007004a3f1c03280e107c60214056861504be1a2c09e8e1c807b09c48da8d8a805f00bc06d850b007a267c06d8e9b013e041c06080d7001a018c022403d805e036c006802f01b6142c68283e1007a0fec03280b90032035c01985eb1d36027c0388ea1228e087406180e101e2096c0258206805f00bc08387c3005e041c05c80470516019400b8ea3013d011e8818106805f011c06b80c1013e0ffc01788e7002d00be038807d017203cc281811d07fe0ddc0728ead19ce1c6c38986eb024e06fc289802f01da014c27780a90bc2426487683c5211a0192029ccf30171011e05c8071012a01f40238017237a3e4c03240478a0604ec04f86c901c2055c80a90ff0152019402984ef0126011c29a8541015a03940b1891e812b02e41ff80950bca1f6a04ac503002e46f403285e51ba501c61fe84850586018687b804280bb3a0c709404d8a56165c105404b80fa01942f581d3049622243aa901f0151011603d8043013e005c06d806500fa02440688fbb0426120c05c8741015203943788669084e02b2021c00b000e027c00b804301ae00640a281050236012c0b981091d4603ba021c0070026010c15181068087027c00b80430dde012c39f8132808703cc00580db1af6357412180b9086602b2003c04d00fa002c06d809f002e017406e80d7005a3b84377873f1f761bcc38486eb0286001c2f7849901c202b4032825901e6010c1e480710d0614c41bd80e5002a011405c80ab0161017606e80d7000e23d404f404d802e027c06e80d7000e11fc261802d00f6013477180db0a2201440e58091015a0f246e9862b0736427c66f80b9013a02a407a86c91c4242e4070404d81ae1bbc23f807b00620f2402691d50151013637a87650dde1d4437b877107ea11fc6ca85d709d61a0410a80fd0751001e02e8017013e037406b8107000e01341e4825f0bd6130c03d849901b21b9488386450aae034c0748621095606d4810835100ca0fd423f83a71f7614d43a089331216) (ReplayFast.packedGroup 6 0x29645ab8b5d0ade0f1c7dd85350aea2d443a0870704461df4134804700da41ca010cb8f090201fc02a8016803b00042f285ed0006013c00b8b5f17562e848e98b98802b00042f285ed0032000c0278017003a43645c58015005e00845af8bab00fe120c7e7402180020fbc1d380190006013c00b821316ba2db403c8b9e802b00042f282ef080206f4001805b0f423bfc320835f000e40ac00a8cd4803b000400c85e50b12013c00e80210f1600e2010c0010bca17b42008019003a00842b28413009e005c110803100522da45b78b6d09d61b8a014c0010bca17b40018019003a0084209804f002e0884290803100522eac2b7878b005d00a6000840109de01344bc401d800217942f685d300321004001804f002e2ddc5bd8b5116c22df45ba801d0aea1a0424184ed0241008600080310bca17b400c85890802000c02780170a420884014803d004200bc01c403d8a5625e45c582dd16c900c60008401037a000c0278287045e001c053402f96ae2d9c5c98b97031204b42ba83f51bee1d7c6ca8b988053000402780170bca00642b78b8e803b2ddc5bd8b7d04262dca00ac0011e1a14643038072800f0b4c74240038002000c8be803c8007012c00140058002013c01880168007000400e80410802009c0148003000a13e42818469082619e465882030bb61352002c00100060f2400c801d008202cc200802f004e00a40de804f002e087c02180070ba60014329867906ea0ac41639037091614b43b4844d037219d425d85730be21864312812505d211d4137879b06063dbc73d82930cfa08ec1128036800f0004200804f002e41bc01840058002087c00183c9003210042e98005014e065400a800700020104027801700320f240218037971601845c840078002087c02183c9003a01040278017000e00c66588ca11956084c657400780020104121804f002e00b41e48401091614b43b484bd0ae604941128659000d0056000801d009e005c5bf8c910ed2300464791bd18a1001e62f8c11237a32a2001c001080219540008041003a00644da8029080200bc00380270cf200546588c910cb2087c34880b3037a000c4c5863f05d20404018870b1122001467080a7006e044c19c40318002100401781bd016600a44c582e9083a001c23c847b0842113402d8eff11920a2414381e7019a0c22001cf6f00060ba473c83070061005600080150a2200a4200802f0082007400c89b5000e009c33c80b3037a0114658852b0d22387c1e1803f1922196431f80af057e149c2fe82e90446014c6a7845f0401014e00080b3080206f41748223056e353c023845f0611011e1478062802b00042888029003a26d400380270cf2011465880150d2200fe7b7846d041100560008029004e100401780b3003a00644da80070a2200fc02281bd002a011c55f8222808f000402c853d146e117c3858f6a802b0004020801d003226d40148401005e001c0138679196202cc288803f015e011434881bd009e005c5088053008e18c422f84530e160ba406a81fb060200542a0808b014a031c19a86590506270a029c001009e005c11782f7060a0bf405d8287051a3bfc23983350115011e0008a371412011c4c982891dfd011e00080bb146e1e2c4c9403f8cf20d1c31f401d8002135c00e403b816e000200ec0010f16012c000803b007e0bec00e846d08be126401e85110082009c200834b0cf218fc057804701a900fe000801d007e104c20081bd0052126401e8007008a1504348803b05aa0104059802f009e005c028865700a6088c51b8be10aaa0f1c6538ca30d022412029c00100821264003803d005200740228051080200bc059803b05aa00fc2098053037a150434880270a5628dc14884f680c301a45c34053800210040de8541009e005c28e8521146e088c028859918fa084c63a4047802a1e6a01fc001080206f4014801d093200f400380450a821a4401d8041005e009c01f80468097166c000404780a225c417e84b0807f000429582d5016600fa01dc001093200f40138401005e00a40de8b0701660ba42f886730c6217f431a801d000e0104022803b0a4e01442ed86570e3a28fc2a38a348077000401380410932001c01e801d080200bc0de80b300520ba4583868f0be219cc02284130c6217f42f886350a4e28dc3238050803b000424c803d000e01040598401005e009c01481bd009e005c10f869100a6007458382e90be217f431890490ce6149c028865700760a24148828f19c226544548221155500ee31884b309d62b1200ec00100a6126401e8027003a00ec4508eff0762170201dc0010932009c01e801d0cf2014c1cb85f7000e1004017844d154200040138679050e0c0c0258ce10076184a00ec001008e0b540298499000e00a401e821f0d220104200802f004e06f4137879b0f16029c00e8015003e15040288f4500c20194118829302260c0c8d98305019e00c2032c0010f160914146806480d3084c5c740658002195c027852b002613c42508a1b0a96287a031c001080206f414490831b5e3382028c001009e005c65b847f172232a40718cbc80970c0c1828474807b000400380b3080200bc0138029037a17b42878051007a012a028c5f10bf642b41ce86d8808f00040ca8511012d01060008047004e00a4200804f002e135c137879b0f16))) (q (q (ReplayFast.packedGroup 5 0x1bd439f86eb0e3e001c1078ed31f76268c10e8c0f196a32f461d8c7d0832062421d8c96800f0004004804f002e00b40018c331946329c2ba805c800b00ec0008003004a009c00e80190012003400a8401037a02cc040800504de1e6c053801f00ae001c174893d07023fbc33c812b02fe3254442832910f10016000804f002e002401680830dea1d9438f81bd0102000c13781310f36029c002801f00ae0614003805100de0ba46ca8fef192500760008027001a000c012804f002e315401d801d18b2317c109813118b900760008c550006013c00b8c6b18de04c400e8c5d005615cc4d740198012000c3ae401580020034200800305ce0b840db879c801b000420080b32316257c27c800d1af2106c23e80138002002403d804f002e01ac5688fcf0b9d00360068dfa8023000439f804f1f76005a006c0012316257c0c580190816047c0d781bd05d217b427c80090102000c027806b0046308c62e8013001a005400840238002013c00b800912be01ac0c589930816047c0d785ed09f200b403d8003078e008c61d8c3d228e3f3c750809b0a6a309c23e821d0cfe232c0238dc109b1008e000800912be01ac0278017237a0f1c024840b023e06bc2f684f9005a04a404186ef0de61bd439f86eb0eca3eec67e89a300ce303c65e821d18fa03ac15b914b008e0c24657808d13690066000840b023e06bc0de82e90bda174c0278017001200b40358ca718aa32a42ba87591d9e323c63a839715420056000840b023e088a004c0010802002400c8015171900464da808d00210056000826f0002135c000804f002e005401185ed1dfe006c00580368053000420086a08047000401a80148037098c00040158002000c0988001002a000c0128022802b000400c80150006009400d90d9080241bc0008003009e005c5c78b8716aa2e241d383f10c71006e0008003004a023c00d40258002101c0fd40238032013c00b8b8f170e15bc5b840218ae600760008401000609bc3cd80a7003e015c82b82388037000420081bd000609e46ee80a700ae237200ac0010032013c00b85ed0bca006c01b8f930029006e00080150bca17b400c840109ea3e3c08f8485011a006c00e829109b22e4200ec0010b1200642f685e5002a3e3c27a808d080206f408f82ef035e12146bc82e90023000427a8401090a008c7c7800308b2113c74b8e8b056200440bc86750f360ae484840118022009200ac0010f1600042008015023e06bc2f282ef0ba600640278017003a2e7c5c98a690aea15bc0198b7504d2088c0238245052500760008019003a195c2008015023e06bc2f282ef0ba6000c02780170042) (ReplayFast.packedGroup 4 0xd5c54b8291008d0046000800f0012000c003819f024a001420081bd0a2200a40598c0115660042007c0010012000c003819f024a001420081bd0a2200a4059862b151a26ca006c007024a001400485110102000c80181dd07360432003c001001200340278017005a02243778ce70dee1c8c00c80050802006c0de8511005202cc001801d15a230ec3c08097030a3a040078007044e31f200ec001001200340278017005a0224377873f0dee139c00c8005080206f428880290166000c1fa85751cee3eec2ea81c70a3a173c1128781012e061400e8c33184e0f247c982b3213e0d2c61a401d99ce043c820401980020014004800d0802006c0de85110052002c059804f002e00b45628cb50f0203dc1cf81e1024a071c1138c78802303ec3c0400d800200240028401216e006c288804f002e00b40018cb900d630e47818dd3195a3294008800c802b0004137909c801b1bbc09b40078002013c00b8009005a3432002c00d000600940028503043e001c02f8c5518ba3164000804f002e3eec3a083f10006308c241800900f600843a6400780021004002906f004e01ac0008005136a0f140048503043e100487a8499004e003400180250102013c00b8007131a04a461d810b187a084c6194007800200240278017005a000c04186ef0de6)) (q (ReplayFast.packedGroup 2 0x2b1454b84830025001e00080070012003c12080050036002c03d8003009e005c63e8c79184e1e2c2418fcf18e9003e000800d000a100485b806b0029003600080070476001420081bd216e0024027826f0eea4094898806a800f00040028029001202040018007001a066c00780110502043409a8fe91a42) (ReplayFast.packedGroup 0 0x8007001a001420090b70036002c0018015044e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25824 : (runProg 6 (evenMask 217) (s25824,get4 s25824 0) p25824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h52 h72 h85 h88 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z5752,Z925,Z925⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z7238 u34 34) u98 98),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2939 121)⟩,⟨⟨Z247,(R (R Z4763 u8 8) u72 72),Z247,Z247⟩,⟨(R u88 Z1228 88),Z6173,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u37 Z2285 37),Z7533,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3219⟩,⟨⟨(R u108 Z607 108),(R (R Z4901 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1427 91),Z6750,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2471,Z3386⟩,⟨⟨Z722,Z5404,Z722,Z722⟩,⟨(R u91 Z1591 91),Z6983,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2740 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z1005 52),Z5846,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2093 121),Z7296,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4807 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6340,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,(R (R Z7735 u34 34) u98 98),Z2348,Z2348⟩,Z3270⟩,⟨⟨(R Z669 u69 69),Z5174,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,Z6833,Z1500,Z1500⟩,(R u52 Z2554 52),Z3475⟩,⟨⟨Z759,Z5437,Z759,Z759⟩,⟨(R u88 Z1650 88),Z7026,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z2802 u102 102),Z3891⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5865,Z1114,Z1114⟩,⟨(R u108 Z2197 108),Z7383,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z480,(R (R Z4856 u8 8) u72 72),Z480,Z480⟩,⟨Z1354,(R (R Z6550 u34 34) u98 98),Z1354,Z1354⟩,⟨(R Z2381 u102 102),Z7784,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3288⟩,⟨⟨Z685,Z5293,Z685,Z685⟩,⟨Z1518,Z6901,Z1518,Z1518⟩,(R Z2645 u116 116),Z3644⟩,⟨⟨Z778,Z5496,Z778,Z778⟩,⟨Z1814,(R (R Z7085 u34 34) u98 98),Z1814,Z1814⟩,Z2839,Z4148⟩⟩,⟨⟨⟨Z139,Z4704,Z139,Z139⟩,⟨(R u88 Z1137 88),Z6058,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z2262 108),Z7455,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3193⟩,⟨⟨(R u91 Z550 91),(R (R Z4884 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),Z6715,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2430,Z3328⟩,⟨⟨Z706,Z5352,Z706,Z706⟩,⟨Z1544,Z6932,Z1544,Z1544⟩,(R u52 Z2662 52),Z3743⟩,⟨⟨(R Z829 u72 72),Z5642,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1895 101),Z7177,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u104 Z2893 104),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4472,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z5776,Z932,Z932⟩,⟨(R u101 Z1998 101),(R (R Z7251 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z272 u38 38),(R (R Z4774 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1236 88),Z6192,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u101 Z2310 101),Z7554,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3251⟩,⟨⟨Z612,Z5062,Z612,Z612⟩,⟨Z1446,(R (R Z6769 u34 34) u98 98),Z1446,Z1446⟩,(R u104 Z2475 104),Z3415⟩,⟨⟨Z728,Z5408,Z728,Z728⟩,⟨(R u91 Z1598 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2753,Z3822⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1027 88),Z5850,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2117,(R (R Z7343 u34 34) u98 98),Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z352 u69 69),(R (R Z4828 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,(R (R Z6362 u34 34) u98 98),Z1307,Z1307⟩,⟨(R Z2354 u38 38),(R (R Z7740 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3274⟩,⟨⟨Z673,Z5178,Z673,Z673⟩,⟨Z1504,(R (R Z6843 u34 34) u98 98),Z1504,Z1504⟩,(R Z2589 u116 116),Z3569⟩,⟨⟨Z764,Z5452,Z764,Z764⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7035,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2806,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4667,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z5872,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R u108 Z2203 108),Z7400,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z497,(R (R Z4862 u8 8) u72 72),Z497,Z497⟩,⟨Z1358,(R (R Z6560 u34 34) u98 98),Z1358,Z1358⟩,⟨Z2392,Z7796,Z2392,Z2392⟩,Z3298⟩,⟨⟨Z689,Z5303,Z689,Z689⟩,⟨Z1530,Z6908,Z1530,Z1530⟩,(R u52 Z2650 52),Z3651⟩,⟨⟨Z789,Z5502,Z789,Z789⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z7132 u34 34) u98 98),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,Z2854,Z4204⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4724,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,Z6080,Z1148,Z1148⟩,⟨(R u108 Z2266 108),Z7477,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3200⟩,⟨⟨(R u91 Z558 91),(R (R Z4888 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),(R (R Z6721 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2435,Z3352⟩,⟨⟨Z710,Z5367,Z710,Z710⟩,⟨Z1548,Z6940,Z1548,Z1548⟩,(R u52 Z2666 52),Z3749⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5732,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1901 101),Z7188,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u88 Z2900 88),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z5783,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z2045 104),(R (R Z7256 u34 34) u98 98),(R u104 Z2045 104),(R u104 Z2045 104)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4780 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1245 88),Z6234,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u101 Z2317 101),(R (R Z7691 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3262⟩,⟨⟨Z642,Z5078,Z642,Z642⟩,⟨(R u85 Z1475 85),(R (R Z6783 u34 34) u98 98),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u108 (R u104 Z2479 104) 108),Z3443⟩,⟨⟨Z739,Z5412,Z739,Z739⟩,⟨(R u88 Z1634 88),(R (R Z7000 u34 34) u98 98),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R Z2777 u38 38),Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4584,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5854,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z2147 108),Z7351,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4836 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,(R (R Z6494 u34 34) u98 98),Z1331,Z1331⟩,⟨Z2367,(R (R Z7758 u34 34) u98 98),Z2367,Z2367⟩,Z3278⟩,⟨⟨Z677,Z5184,Z677,Z677⟩,⟨Z1509,Z6869,Z1509,Z1509⟩,(R (R Z2593 u98 98) u116 116),Z3595⟩,⟨⟨Z770,Z5463,Z770,Z770⟩,⟨Z1773,Z7051,Z1773,Z1773⟩,Z2821,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1128 85),(R (R Z5992 u34 34) u98 98),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2254 108),(R (R Z7434 u34 34) u98 98),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z507,(R (R Z4866 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1380 91),(R (R Z6564 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z7841,Z2406,Z2406⟩,Z3304⟩,⟨⟨Z695,Z5322,Z695,Z695⟩,⟨Z1536,Z6918,Z1536,Z1536⟩,(R u52 Z2654 52),Z3666⟩,⟨⟨Z806,Z5507,Z806,Z806⟩,⟨(R u37 Z1879 37),Z7140,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2858,Z4240⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4745 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R u85 Z1178 85) 88),Z6094,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u108 Z2270 108),(R (R Z7512 u34 34) u98 98),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3204⟩,⟨⟨(R Z589 u44 44),(R (R Z4893 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),Z6729,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2451,Z3373⟩,⟨⟨Z714,Z5377,Z714,Z714⟩,⟨Z1552,(R (R Z6949 u34 34) u98 98),Z1552,Z1552⟩,(R u52 Z2672 52),Z3756⟩,⟨⟨Z896,Z5736,Z896,Z896⟩,⟨(R u37 Z1970 37),Z7197,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2930 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4520,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z5840,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z7280,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z322 u8 8),(R (R Z4793 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z6294,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z2329,(R (R Z7696 u34 34) u98 98),Z2329,Z2329⟩,Z3266⟩,⟨⟨Z660,Z5085,Z660,Z660⟩,⟨Z1483,Z6804,Z1483,Z1483⟩,(R u121 Z2525 121),Z3456⟩,⟨⟨Z754,Z5425,Z754,Z754⟩,⟨Z1644,Z7008,Z1644,Z1644⟩,Z2784,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5861,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2159 108),(R (R Z7359 u34 34) u98 98),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3052⟩,⟨⟨Z471,(R (R Z4852 u8 8) u72 72),Z471,Z471⟩,⟨Z1349,(R (R Z6534 u34 34) u98 98),Z1349,Z1349⟩,⟨(R Z2376 u102 102),(R (R Z7766 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3282⟩,⟨⟨Z681,Z5190,Z681,Z681⟩,⟨Z1513,Z6876,Z1513,Z1513⟩,Z2639,Z3613⟩,⟨⟨Z774,Z5490,Z774,Z774⟩,⟨Z1791,(R (R Z7072 u34 34) u98 98),Z1791,Z1791⟩,Z2830,Z4080⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1132 88),Z6040,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z2258 108),(R (R Z7448 u34 34) u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3173⟩,⟨⟨Z511,(R (R Z4876 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1384 91),Z6590,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2415,Z3311⟩,⟨⟨Z701,Z5340,Z701,Z701⟩,⟨Z1540,Z6926,Z1540,Z1540⟩,(R u52 Z2658 52),Z3708⟩,⟨⟨(R Z825 u72 72),Z5633,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1883 37),Z7164,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u52 Z2864 52),Z4264⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4756 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1184 88),Z6114,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2274 108),(R (R Z7526 u34 34) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3208⟩,⟨⟨(R u108 Z600 108),(R (R Z4897 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),Z6746,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 (R u104 Z2466 104) 108),Z3380⟩,⟨⟨Z718,Z5397,Z718,Z718⟩,⟨(R u91 Z1580 91),Z6956,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2732 101),Z3799⟩,⟨⟨Z906,Z5748,Z906,Z906⟩,⟨(R u37 Z1974 37),(R (R Z7205 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2934 121),Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z5769,Z929,Z929⟩,⟨(R u101 Z1995 101),Z7239,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4764 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u88 Z1231 88),Z6175,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u37 Z2291 37),Z7534,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3233⟩,⟨⟨(R u108 Z609 108),(R (R Z4902 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1428 91),Z6753,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u108 (R u104 Z2472 104) 108),Z3388⟩,⟨⟨Z723,Z5405,Z723,Z723⟩,⟨(R u91 Z1592 91),Z6986,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3817⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4544,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1016 88),Z5847,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u121 Z2102 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4808 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6342,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z7736 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3271⟩,⟨⟨(R Z670 u69 69),Z5175,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z6837,Z1501,Z1501⟩,Z2574,Z3495⟩,⟨⟨Z760,Z5438,Z760,Z760⟩,⟨(R u88 Z1652 88),Z7028,(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R Z2803 u102 102),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4659,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,Z5869,Z1115,Z1115⟩,⟨(R u108 Z2198 108),Z7385,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z488,(R (R Z4857 u8 8) u72 72),Z488,Z488⟩,⟨Z1355,(R (R Z6551 u34 34) u98 98),Z1355,Z1355⟩,⟨Z2382,Z7785,Z2382,Z2382⟩,Z3291⟩,⟨⟨Z686,Z5294,Z686,Z686⟩,⟨Z1526,Z6902,Z1526,Z1526⟩,Z2646,Z3645⟩,⟨⟨Z780,Z5497,Z780,Z780⟩,⟨Z1817,(R (R Z7118 u34 34) u98 98),Z1817,Z1817⟩,Z2840,Z4176⟩⟩,⟨⟨⟨Z141,Z4712,Z141,Z141⟩,⟨Z1138,(R (R Z6062 u34 34) u98 98),Z1138,Z1138⟩,⟨(R u108 Z2263 108),Z7458,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3194⟩,⟨⟨(R u91 Z554 91),(R (R Z4885 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z6716,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2431,Z3339⟩,⟨⟨Z707,Z5357,Z707,Z707⟩,⟨Z1545,Z6935,Z1545,Z1545⟩,(R u52 Z2663 52),Z3745⟩,⟨⟨(R u65 Z859 65),Z5646,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1896 101),(R (R Z7178 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u88 Z2894 88),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4480,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,Z5779,Z933,Z933⟩,⟨(R u101 Z1999 101),(R (R Z7252 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4776 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u88 Z1238 88),(R (R Z6194 u34 34) u98 98),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z2311 101),Z7555,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3258⟩,⟨⟨Z618,Z5068,Z618,Z618⟩,⟨Z1447,Z6773,Z1447,Z1447⟩,(R u104 Z2476 104),Z3432⟩,⟨⟨Z729,Z5409,Z729,Z729⟩,⟨Z1606,(R (R Z6996 u34 34) u98 98),Z1606,Z1606⟩,Z2771,Z3823⟩⟩,⟨⟨⟨Z35,Z4572,Z35,Z35⟩,⟨Z1029,Z5851,Z1029,Z1029⟩,⟨(R (R Z2138 u34 34) u44 44),Z7344,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4832 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1324,(R (R Z6364 u34 34) u98 98),Z1324,Z1324⟩,⟨Z2358,(R (R Z7754 u34 34) u98 98),Z2358,Z2358⟩,Z3275⟩,⟨⟨Z674,Z5179,Z674,Z674⟩,⟨Z1505,(R (R Z6845 u34 34) u98 98),Z1505,Z1505⟩,(R (R Z2590 u98 98) u116 116),Z3570⟩,⟨⟨Z765,Z5458,Z765,Z765⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7036,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2810,(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4668,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z5956,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨(R u108 Z2205 108),(R (R Z7401 u34 34) u98 98),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z499,(R (R Z4863 u8 8) u72 72),Z499,Z499⟩,⟨(R u27 Z1377 27),(R (R Z6561 u34 34) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,Z7834,Z2401,Z2401⟩,Z3301⟩,⟨⟨Z690,Z5309,Z690,Z690⟩,⟨Z1532,Z6911,Z1532,Z1532⟩,(R u52 Z2651 52),Z3661⟩,⟨⟨(R Z799 u8 8),Z5503,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u104 Z1851 104),(R (R Z7134 u34 34) u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2855,Z4212⟩⟩,⟨⟨⟨Z165,Z4728,Z165,Z165⟩,⟨(R u88 (R u85 Z1175 85) 88),Z6082,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u108 Z2267 108),Z7480,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3201⟩,⟨⟨Z565,(R (R Z4889 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1395 27),Z6722,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2438,Z3353⟩,⟨⟨Z711,Z5370,Z711,Z711⟩,⟨Z1549,Z6941,Z1549,Z1549⟩,(R u52 Z2667 52),Z3750⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5733,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z7191,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u104 (R u88 Z2901 88) 104),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4504,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z5785,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z2054 104),Z7259,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4783 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6238,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u101 Z2320 101),(R (R Z7692 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3263⟩,⟨⟨Z647,Z5082,Z647,Z647⟩,⟨Z1476,Z6787,Z1476,Z1476⟩,(R u108 Z2480 108),Z3445⟩,⟨⟨Z751,Z5414,Z751,Z751⟩,⟨(R u88 Z1640 88),Z7003,(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R Z2778 u38 38),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4608,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5857,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2150,(R (R Z7353 u34 34) u98 98),Z2150,Z2150⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4838 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1344,(R (R Z6496 u34 34) u98 98),Z1344,Z1344⟩,⟨Z2368,(R (R Z7760 u34 34) u98 98),Z2368,Z2368⟩,Z3279⟩,⟨⟨Z678,Z5186,Z678,Z678⟩,⟨Z1510,Z6871,Z1510,Z1510⟩,Z2594,Z3596⟩,⟨⟨Z771,Z5468,Z771,Z771⟩,⟨Z1786,(R (R Z7058 u34 34) u98 98),Z1786,Z1786⟩,Z2824,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4676,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1129 85),Z6018,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 Z2255 108),Z7438,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3158⟩,⟨⟨Z508,(R (R Z4867 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1381 91),(R (R Z6566 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,Z7842,Z2407,Z2407⟩,Z3305⟩,⟨⟨Z698,Z5324,Z698,Z698⟩,⟨Z1537,Z6921,Z1537,Z1537⟩,(R u52 Z2655 52),Z3668⟩,⟨⟨Z807,Z5508,Z807,Z807⟩,⟨(R u37 Z1880 37),Z7142,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2859,Z4244⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4748 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1180 88),Z6096,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2271 108),Z7516,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3205⟩,⟨⟨Z592,(R (R Z4894 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1402 27),Z6730,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2462 108),Z3375⟩,⟨⟨Z715,Z5378,Z715,Z715⟩,⟨(R u27 Z1565 27),Z6950,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2700,Z3757⟩,⟨⟨Z898,Z5737,Z898,Z898⟩,⟨(R u37 Z1971 37),Z7200,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2931 121),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z5841,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z7284,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z323 u8 8),(R (R Z4794 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z6310 u34 34) u98 98),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2333,Z7699,Z2333,Z2333⟩,Z3267⟩,⟨⟨(R Z665 u69 69),Z5153,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1487 85),Z6805,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u121 Z2529 121),Z3469⟩,⟨⟨Z755,Z5431,Z755,Z755⟩,⟨(R u88 Z1646 88),Z7022,(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2790,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4636,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z5862,Z1095,Z1095⟩,⟨Z2162,(R (R Z7360 u34 34) u98 98),Z2162,Z2162⟩,(R u108 Z3094 108)⟩,⟨⟨Z472,(R (R Z4853 u8 8) u72 72),Z472,Z472⟩,⟨Z1350,(R (R Z6536 u34 34) u98 98),Z1350,Z1350⟩,⟨(R Z2377 u102 102),(R (R Z7767 u34 34) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3283⟩,⟨⟨Z682,Z5191,Z682,Z682⟩,⟨Z1515,Z6881,Z1515,Z1515⟩,(R Z2641 u116 116),Z3615⟩,⟨⟨Z775,Z5491,Z775,Z775⟩,⟨Z1797,Z7077,Z1797,Z1797⟩,Z2831,Z4108⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1134 88),Z6042,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z2259 108),(R (R Z7450 u34 34) u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3174⟩,⟨⟨(R u27 Z518 27),(R (R Z4881 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z6682,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2417,Z3315⟩,⟨⟨Z703,Z5341,Z703,Z703⟩,⟨Z1541,Z6927,Z1541,Z1541⟩,(R u52 Z2659 52),Z3713⟩,⟨⟨Z826,Z5637,Z826,Z826⟩,⟨(R u37 Z1885 37),Z7165,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2870 52),Z4272⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4757 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1190 85),(R (R Z6130 u34 34) u98 98),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2275 108),(R (R Z7528 u34 34) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3209⟩,⟨⟨Z603,(R (R Z4898 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1424 91),Z6747,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2468 108),Z3382⟩,⟨⟨Z719,Z5401,Z719,Z719⟩,⟨(R u91 Z1585 91),Z6957,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2734 101),Z3810⟩,⟨⟨Z909,Z5749,Z909,Z909⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7209,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2935 121),Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4464,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z930,Z5774,Z930,Z930⟩,⟨(R u101 Z1996 101),Z7242,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4766 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u88 Z1232 88),Z6178,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2304 101),Z7538,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3245⟩,⟨⟨(R u108 Z610 108),(R (R Z4903 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1429 91),(R (R Z6754 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2473 108),Z3390⟩,⟨⟨Z724,Z5406,Z724,Z724⟩,⟨(R u91 Z1596 91),Z6990,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1021 88),Z5848,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u121 Z2106 121),Z7301,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4826 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6344,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z7738 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3272⟩,⟨⟨Z671,Z5176,Z671,Z671⟩,⟨Z1502,(R (R Z6839 u34 34) u98 98),Z1502,Z1502⟩,Z2585,Z3496⟩,⟨⟨Z761,Z5441,Z761,Z761⟩,⟨Z1655,Z7029,Z1655,Z1655⟩,(R Z2804 u102 102),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4660,Z88,Z88⟩,⟨(R u88 (R u85 Z1122 85) 88),Z5870,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u108 Z2200 108),Z7390,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z491,(R (R Z4858 u8 8) u72 72),Z491,Z491⟩,⟨Z1356,(R (R Z6552 u34 34) u98 98),Z1356,Z1356⟩,⟨Z2388,Z7786,Z2388,Z2388⟩,Z3293⟩,⟨⟨Z687,Z5297,Z687,Z687⟩,⟨Z1528,Z6906,Z1528,Z1528⟩,(R u52 Z2648 52),Z3647⟩,⟨⟨Z784,Z5498,Z784,Z784⟩,⟨Z1818,(R (R Z7128 u34 34) u98 98),Z1818,Z1818⟩,Z2841,Z4180⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4716,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1140,(R (R Z6064 u34 34) u98 98),Z1140,Z1140⟩,⟨(R u108 Z2264 108),Z7474,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3198⟩,⟨⟨(R u91 Z555 91),(R (R Z4886 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),Z6717,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2432,Z3341⟩,⟨⟨Z708,Z5361,Z708,Z708⟩,⟨Z1546,(R (R Z6936 u34 34) u98 98),Z1546,Z1546⟩,(R u52 Z2664 52),Z3746⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5651,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1898 101),Z7182,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u104 (R u88 Z2895 88) 104),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z934,Z5780,Z934,Z934⟩,⟨(R u101 Z2000 101),(R (R Z7254 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4777 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1240 88),(R (R Z6196 u34 34) u98 98),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u101 Z2313 101),Z7556,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3259⟩,⟨⟨Z621,Z5069,Z621,Z621⟩,⟨(R Z1469 u21 21),Z6777,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2477,Z3433⟩,⟨⟨Z732,Z5410,Z732,Z732⟩,⟨Z1622,(R (R Z6998 u34 34) u98 98),Z1622,Z1622⟩,(R Z2774 u38 38),Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4576,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),Z5852,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R Z2141 u34 34) u44 44),Z7347,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4833 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z6390,Z1329,Z1329⟩,⟨Z2359,(R (R Z7756 u34 34) u98 98),Z2359,Z2359⟩,Z3276⟩,⟨⟨Z675,Z5180,Z675,Z675⟩,⟨Z1506,(R (R Z6846 u34 34) u98 98),Z1506,Z1506⟩,(R (R Z2591 u98 98) u116 116),Z3572⟩,⟨⟨Z766,Z5461,Z766,Z766⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7043 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2811,(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4669,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1126 85),Z5988,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2222,Z7402,Z2222,Z2222⟩,(R u121 Z3143 121)⟩,⟨⟨Z505,(R (R Z4864 u8 8) u72 72),Z505,Z505⟩,⟨(R u91 Z1378 91),(R (R Z6562 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,Z7835,Z2403,Z2403⟩,Z3302⟩,⟨⟨Z691,Z5320,Z691,Z691⟩,⟨Z1533,Z6915,Z1533,Z1533⟩,(R u52 Z2652 52),Z3663⟩,⟨⟨(R Z801 u8 8),Z5505,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u108 Z1853 108),(R (R Z7135 u34 34) u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2856,Z4220⟩⟩,⟨⟨⟨Z183,Z4732,Z183,Z183⟩,⟨(R u88 (R u85 Z1176 85) 88),Z6084,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u108 Z2268 108),Z7486,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3202⟩,⟨⟨Z576,(R (R Z4890 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1396 27),Z6725,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2439,Z3359⟩,⟨⟨Z712,Z5372,Z712,Z712⟩,⟨Z1550,Z6944,Z1550,Z1550⟩,(R u52 Z2668 52),Z3752⟩,⟨⟨Z883,Z5734,Z883,Z883⟩,⟨Z1958,(R (R Z7192 u34 34) u98 98),Z1958,Z1958⟩,(R u104 (R u88 Z2905 88) 104),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z5786,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z7260,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u57 Z2955 57)⟩,⟨⟨Z300,(R (R Z4789 u8 8) u72 72),Z300,Z300⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z6254 u34 34) u98 98),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u101 Z2322 101),(R (R Z7694 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3264⟩,⟨⟨Z648,Z5083,Z648,Z648⟩,⟨(R u85 Z1481 85),(R (R Z6796 u34 34) u98 98),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u104 Z2481 104),Z3446⟩,⟨⟨Z752,Z5415,Z752,Z752⟩,⟨(R u88 Z1641 88),Z7004,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R Z2779 u38 38),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4612,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5858,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2155 108),(R (R Z7356 u34 34) u98 98),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4847 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z6500,Z1345,Z1345⟩,⟨Z2371,(R (R Z7761 u34 34) u98 98),Z2371,Z2371⟩,Z3280⟩,⟨⟨Z679,Z5187,Z679,Z679⟩,⟨Z1511,Z6872,Z1511,Z1511⟩,(R u52 Z2600 52),Z3603⟩,⟨⟨Z772,Z5471,Z772,Z772⟩,⟨Z1787,Z7063,Z1787,Z1787⟩,Z2827,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1130 85),Z6026,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u108 Z2256 108),(R (R Z7444 u34 34) u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3160⟩,⟨⟨Z509,(R (R Z4869 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1382 91),(R (R Z6568 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2409,Z3306⟩,⟨⟨Z699,Z5326,Z699,Z699⟩,⟨Z1538,(R (R Z6922 u34 34) u98 98),Z1538,Z1538⟩,(R u52 Z2656 52),Z3670⟩,⟨⟨Z810,Z5602,Z810,Z810⟩,⟨(R u37 Z1881 37),Z7144,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u52 Z2860 52),Z4251⟩⟩,⟨⟨⟨Z191,(R (R Z4749 u8 8) u72 72),Z191,Z191⟩,⟨(R u88 Z1181 88),Z6098,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2272 108),(R (R Z7522 u34 34) u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3206⟩,⟨⟨(R u108 Z595 108),(R (R Z4895 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1421 91),(R (R Z6738 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u104 Z2463 104),Z3376⟩,⟨⟨Z716,Z5379,Z716,Z716⟩,⟨(R u27 Z1566 27),Z6953,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2703 37),Z3763⟩,⟨⟨Z901,Z5741,Z901,Z901⟩,⟨(R u37 Z1972 37),Z7201,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2932 121),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4532,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5842,Z989,Z989⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z7285,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z324 u8 8),(R (R Z4796 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6326,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z7720,Z2342,Z2342⟩,Z3268⟩,⟨⟨(R Z666 u69 69),Z5154,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),(R (R Z6829 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2541,Z3470⟩,⟨⟨Z757,Z5432,Z757,Z757⟩,⟨(R u88 Z1647 88),Z7024,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2797,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,Z5863,Z1112,Z1112⟩,⟨(R Z2168 u98 98),(R (R Z7361 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u108 Z3097 108)⟩,⟨⟨Z475,(R (R Z4854 u8 8) u72 72),Z475,Z475⟩,⟨Z1352,(R (R Z6546 u34 34) u98 98),Z1352,Z1352⟩,⟨(R Z2379 u102 102),(R (R Z7768 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3284⟩,⟨⟨Z683,Z5192,Z683,Z683⟩,⟨Z1516,Z6883,Z1516,Z1516⟩,(R Z2642 u116 116),Z3620⟩,⟨⟨Z776,Z5494,Z776,Z776⟩,⟨Z1812,Z7079,Z1812,Z1812⟩,Z2834,Z4112⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1135 88),Z6044,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z2260 108),(R (R Z7451 u34 34) u98 98),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3178⟩,⟨⟨(R u27 Z522 27),(R (R Z4882 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z6706,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2418,Z3316⟩,⟨⟨Z704,Z5346,Z704,Z704⟩,⟨Z1542,Z6930,Z1542,Z1542⟩,(R u52 Z2660 52),Z3715⟩,⟨⟨(R Z827 u72 72),Z5640,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7166,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u104 Z2888 104),Z4280⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4761 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1193,(R (R Z6132 u34 34) u98 98),Z1193,Z1193⟩,⟨Z2276,(R (R Z7529 u34 34) u98 98),Z2276,Z2276⟩,Z3210⟩,⟨⟨(R u108 Z604 108),(R (R Z4899 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1425 91),Z6748,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u104 Z2469 104),Z3384⟩,⟨⟨Z720,Z5402,Z720,Z720⟩,⟨(R u91 Z1586 91),Z6958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3811⟩,⟨⟨Z920,Z5750,Z920,Z920⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7210,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2936 121),Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4468,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z5775,Z931,Z931⟩,⟨(R u101 Z1997 101),(R (R Z7248 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4767 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u88 Z1234 88),Z6180,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u101 Z2307 101),Z7552,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3246⟩,⟨⟨(R u108 Z611 108),Z5060,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1430 91),Z6768,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u108 Z2474 108),Z3413⟩,⟨⟨Z726,Z5407,Z726,Z726⟩,⟨(R u91 Z1597 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4552,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1026 88),Z5849,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2112,(R (R Z7310 u34 34) u98 98),Z2112,Z2112⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4827 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6358,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),(R (R Z7739 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3273⟩,⟨⟨Z672,Z5177,Z672,Z672⟩,⟨Z1503,(R (R Z6842 u34 34) u98 98),Z1503,Z1503⟩,(R (R Z2588 u98 98) u116 116),Z3563⟩,⟨⟨Z763,Z5443,Z763,Z763⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7030,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2805 u102 102),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4664,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5871,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u108 Z2201 108),Z7395,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z495,(R (R Z4861 u8 8) u72 72),Z495,Z495⟩,⟨Z1357,(R (R Z6558 u34 34) u98 98),Z1357,Z1357⟩,⟨Z2389,Z7795,Z2389,Z2389⟩,Z3294⟩,⟨⟨Z688,Z5299,Z688,Z688⟩,⟨Z1529,(R (R Z6907 u34 34) u98 98),Z1529,Z1529⟩,(R u52 Z2649 52),Z3649⟩,⟨⟨Z787,Z5500,Z787,Z787⟩,⟨(R u52 Z1828 52),(R (R Z7131 u34 34) u98 98),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2853,Z4184⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4720,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1141,Z6068,Z1141,Z1141⟩,⟨(R u108 Z2265 108),Z7476,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3199⟩,⟨⟨(R u91 Z557 91),(R (R Z4887 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),Z6720,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2433,Z3351⟩,⟨⟨Z709,Z5366,Z709,Z709⟩,⟨Z1547,Z6937,Z1547,Z1547⟩,(R u52 Z2665 52),Z3747⟩,⟨⟨(R u65 Z866 65),Z5712,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1899 101),Z7183,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u104 Z2899 104),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4496,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5781,Z935,Z935⟩,⟨(R u104 Z2042 104),(R (R Z7255 u34 34) u98 98),(R u104 Z2042 104),(R u104 Z2042 104)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4778 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1242 88),Z6232,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u101 Z2316 101),(R (R Z7688 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3260⟩,⟨⟨Z640,Z5071,Z640,Z640⟩,⟨Z1470,Z6779,Z1470,Z1470⟩,(R u108 (R u104 Z2478 104) 108),Z3441⟩,⟨⟨Z733,Z5411,Z733,Z733⟩,⟨(R Z1628 u24 24),(R (R Z6999 u34 34) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2776 u38 38),Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4580,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1039 u116 116),Z5853,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z2144 108),Z7350,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z437 65),(R (R Z4834 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,Z6398,Z1330,Z1330⟩,⟨Z2361,(R (R Z7757 u34 34) u98 98),Z2361,Z2361⟩,Z3277⟩,⟨⟨Z676,Z5183,Z676,Z676⟩,⟨Z1507,(R (R Z6847 u34 34) u98 98),Z1507,Z1507⟩,(R Z2592 u98 98),Z3591⟩,⟨⟨Z768,Z5462,Z768,Z768⟩,⟨Z1765,Z7050,Z1765,Z1765⟩,Z2813,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1127 85),(R (R Z5990 u34 34) u98 98),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2251 108),Z7405,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z506,(R (R Z4865 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1379 91),(R (R Z6563 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,Z7840,Z2404,Z2404⟩,Z3303⟩,⟨⟨Z694,Z5321,Z694,Z694⟩,⟨Z1535,Z6917,Z1535,Z1535⟩,(R u52 Z2653 52),Z3665⟩,⟨⟨(R Z803 u8 8),Z5506,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z7136 u34 34) u98 98),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z2857,Z4227⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4736 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 (R u85 Z1177 85) 88),Z6090,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u108 Z2269 108),Z7487,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3203⟩,⟨⟨(R Z588 u44 44),(R (R Z4891 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1398 27),Z6726,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2445,Z3372⟩,⟨⟨Z713,Z5376,Z713,Z713⟩,⟨Z1551,Z6945,Z1551,Z1551⟩,(R u52 Z2670 52),Z3754⟩,⟨⟨Z894,Z5735,Z894,Z894⟩,⟨(R u37 Z1969 37),Z7196,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2929 57),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4516,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z5839,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z7278,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z321 u8 8),(R (R Z4792 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z6256 u34 34) u98 98),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2325,(R (R Z7695 u34 34) u98 98),Z2325,Z2325⟩,Z3265⟩,⟨⟨Z654,Z5084,Z654,Z654⟩,⟨(R u85 Z1482 85),Z6800,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u121 Z2516 121),Z3449⟩,⟨⟨Z753,Z5417,Z753,Z753⟩,⟨(R u88 Z1643 88),Z7007,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2780,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5860,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2156 108),(R (R Z7357 u34 34) u98 98),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z459,(R (R Z4849 u8 8) u72 72),Z459,Z459⟩,⟨Z1347,Z6528,Z1347,Z1347⟩,⟨Z2374,(R (R Z7762 u34 34) u98 98),Z2374,Z2374⟩,Z3281⟩,⟨⟨Z680,Z5189,Z680,Z680⟩,⟨Z1512,Z6873,Z1512,Z1512⟩,Z2632,Z3604⟩,⟨⟨Z773,Z5489,Z773,Z773⟩,⟨Z1788,Z7068,Z1788,Z1788⟩,Z2829,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1131 85),Z6038,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2257 108),(R (R Z7447 u34 34) u98 98),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3172⟩,⟨⟨Z510,(R (R Z4874 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1383 91),Z6580,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2411,Z3308⟩,⟨⟨Z700,Z5334,Z700,Z700⟩,⟨Z1539,Z6923,Z1539,Z1539⟩,(R u52 Z2657 52),Z3707⟩,⟨⟨(R Z824 u72 72),Z5632,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1882 37),Z7160,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2861,Z4252⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4750 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1182 88),Z6100,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2273 108),(R (R Z7525 u34 34) u98 98),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3207⟩,⟨⟨(R u108 Z598 108),(R (R Z4896 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1422 91),Z6743,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2465,Z3378⟩,⟨⟨Z717,Z5380,Z717,Z717⟩,⟨(R u27 Z1570 27),Z6954,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2729 101),Z3793⟩,⟨⟨Z905,Z5747,Z905,Z905⟩,⟨(R u37 Z1973 37),Z7204,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2933 121),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z999 52),Z5845,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u57 Z2067 57),Z7286,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2976 121)⟩,⟨⟨Z326,(R (R Z4800 u8 8) u72 72),Z326,Z326⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6338,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z7721,Z2345,Z2345⟩,Z3269⟩,⟨⟨(R Z668 u69 69),Z5173,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1496,Z6830,Z1496,Z1496⟩,Z2548,Z3472⟩,⟨⟨Z758,Z5433,Z758,Z758⟩,⟨(R u88 Z1649 88),Z7025,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z2800 u102 102),Z3887⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4652,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,Z5864,Z1113,Z1113⟩,⟨Z2170,Z7365,Z2170,Z2170⟩,(R Z3100 u116 116)⟩,⟨⟨Z478,(R (R Z4855 u8 8) u72 72),Z478,Z478⟩,⟨Z1353,(R (R Z6548 u34 34) u98 98),Z1353,Z1353⟩,⟨(R Z2380 u102 102),Z7782,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3285⟩,⟨⟨Z684,Z5242,Z684,Z684⟩,⟨Z1517,(R (R Z6891 u34 34) u98 98),Z1517,Z1517⟩,(R Z2644 u116 116),Z3642⟩,⟨⟨Z777,Z5495,Z777,Z777⟩,⟨Z1813,Z7081,Z1813,Z1813⟩,Z2837,Z4116⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4700,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1136 88),Z6046,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z2261 108),(R (R Z7452 u34 34) u98 98),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3192⟩,⟨⟨(R u91 Z544 91),(R (R Z4883 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z6714,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2429,Z3326⟩,⟨⟨Z705,Z5350,Z705,Z705⟩,⟨Z1543,Z6931,Z1543,Z1543⟩,(R u52 Z2661 52),Z3742⟩,⟨⟨(R Z828 u72 72),Z5641,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1894 101),Z7171,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u88 Z2889 88),Z4284⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4762 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1194,Z6162,Z1194,Z1194⟩,⟨(R u37 Z2278 37),(R (R Z7530 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3211⟩,⟨⟨(R u108 Z606 108),(R (R Z4900 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1426 91),Z6749,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u104 Z2470 104),Z3385⟩,⟨⟨Z721,Z5403,Z721,Z721⟩,⟨(R u91 Z1590 91),(R (R Z6982 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2738 101),Z3814⟩,⟨⟨Z922,Z5751,Z922,Z922⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7214,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2938 121),Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25824 ok25824)
