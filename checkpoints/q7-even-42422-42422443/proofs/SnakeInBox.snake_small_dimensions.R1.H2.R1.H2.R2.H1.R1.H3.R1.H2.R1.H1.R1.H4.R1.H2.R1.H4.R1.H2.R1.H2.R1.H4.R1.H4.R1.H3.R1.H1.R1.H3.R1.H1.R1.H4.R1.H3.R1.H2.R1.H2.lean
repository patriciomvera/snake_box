import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s25840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 6862999537914772619308) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184283858) (lf 8191048000041778364428) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 8707908158857985982556) (lf 16443547861) (lf 16443547861))) (node (node (lf 900812293645844612) (lf 1116985075893731368) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2023591) (lf 9298113878533520130106) (lf 2023591) (lf 2023591)) (node (lf 16980386013) (lf 90169483231246) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 10330573028832560988168) (lf 1008913531397734458) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228341807) (lf 12013600776) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 10335109146) (lf 1892455) (lf 1892455)) (lf 3440913)) (node (node (lf 29139809902627) (lf 1144037463741677664) (lf 29139809902627) (lf 29139809902627)) (node (lf 745551) (lf 78074452492296) (lf 745551) (lf 745551)) (node (lf 16980484269) (lf 12617187388) (lf 16980484269) (lf 16980484269)) (lf 3342663))) (node (node (node (lf 1597579) (lf 963877532842246168) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 9150539918246993887276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798001593970114710) (lf 1071933684510441484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113643491687329514818043960)) (node (node (lf 918828891447050372) (lf 963877534184423468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622837) (lf 8265096218100487585864) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 140747018862606) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841377)) (node (node (lf 1269909) (lf 1026927930309902400) (lf 1269909) (lf 1269909)) (node (lf 1441187619047702584) (lf 12013699092) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 57731273498665) (lf 999883785980543002) (lf 57731273498665) (lf 57731273498665)) (lf 3293467)) (node (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 999873890375516168) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 15570108504) (lf 140203773452463) (lf 140203773452463)) (lf 3244381))) (node (node (node (lf 10000343173) (lf 837756401438113822) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 8412580084404233699374) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 8707754992490189996044) (lf 66526426865689) (lf 66526426865689)) (lf 17114816731)) (node (node (lf 1220629) (lf 900827139535339566) (lf 1220629) (lf 1220629)) (node (lf 35738222026797) (lf 9150620998433449492552) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337444088922200) (lf 8781713106670514438158) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 17249050873)) (node (node (lf 12684796045) (lf 1117002671837872200) (lf 12684796045) (lf 12684796045)) (node (lf 1459212463857270788) (lf 16577511494) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 15638241449) (lf 122056797306916) (lf 15638241449) (lf 15638241449)) (lf 3359023)) (node (node (lf 15503515811) (lf 9150593950447406153752) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1044909887320686600) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 130857722298476) (lf 2007267) (lf 2007267)) (lf 3539303))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 466967) (lf 9298185929530488422446) (lf 466967) (lf 466967)) (node (lf 14967070931) (lf 8707908114877520871436) (lf 14967070931) (lf 14967070931)) (lf 139105067180221)) (node (node (lf 5838675991) (lf 878307492533633076) (lf 5838675991) (lf 5838675991)) (node (lf 106115557138605) (lf 9150611997831264501844) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 891794095985967124) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 122606218076303) (lf 1008923977362178134) (lf 122606218076303) (lf 122606218076303)) (node (lf 5973286983) (lf 17180917879) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 9445795905419894161444) (lf 1941613) (lf 1941613)) (lf 3408193)) (node (node (lf 128104447385737) (lf 9371846801737359360040) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679561) (lf 9445372553860781031436) (lf 1679561) (lf 1679561)) (node (lf 8121131109) (lf 8781650087062056714310) (lf 8121131109) (lf 8121131109)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 878294296514854936) (lf 286739) (lf 286739)) (node (lf 59926403964941) (lf 7084387488397454164012) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364884) (lf 90169349013516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991351) (lf 8781695136252470034526) (lf 991351) (lf 991351))) (node (node (lf 1138699) (lf 1144021519011135528) (lf 1138699) (lf 1138699)) (node (lf 3825639465) (lf 9371846814931498893376) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701915) (lf 9529802766) (lf 69825498701915) (lf 69825498701915)) (lf 115457138711704186634747966)) (node (node (lf 12416393353) (lf 1116994971498381370) (lf 12416393353) (lf 12416393353)) (node (lf 8523341871) (lf 12013633548) (lf 8523341871) (lf 8523341871)) (node (lf 108203214755541699262988326) (lf 10335485978) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227925)) (node (node (lf 55528894341157) (lf 1135032459752079460) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695949) (lf 81372987424776) (lf 1695949) (lf 1695949)) (node (lf 61030076833839) (lf 129754989428796) (lf 61030076833839) (lf 61030076833839)) (lf 3260747))) (node (node (node (lf 1089541) (lf 1026927927625547800) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 8412724198492798189612) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106603545) (lf 120955675049996) (lf 48934106603545) (lf 48934106603545)) (lf 1153058410315284664)) (node (node (lf 5301854223) (lf 1026927928967725100) (lf 5301854223) (lf 5301854223)) (node (lf 12416524441) (lf 9371900862525073948744) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 8191246159524894654478) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023611969)) (node (node (lf 10403094669) (lf 1135012668542779456) (lf 10403094669) (lf 10403094669)) (node (lf 1441222253865320504) (lf 12013748250) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 66527500738633) (lf 1153006175592841242) (lf 66527500738633) (lf 66527500738633)) (lf 3227941)) (node (node (lf 8412526037914533249156) (lf 9150359763266782461976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 893005) (lf 103363220307976) (lf 893005) (lf 893005)) (node (lf 1958121) (lf 122060555403356) (lf 1958121) (lf 1958121)) (lf 3211615))) (node (node (node (lf 1105927) (lf 954870333990141982) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 8412616113201252728878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426767385) (lf 999876089399148556) (lf 66526426767385) (lf 66526426767385)) (lf 9372081034554964132026)) (node (node (lf 83418980840614172431630340) (lf 1008901983371526190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860077) (lf 9372081006510169096264) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 738671708655091732) (lf 1843423) (lf 1843423)) (lf 17249050817)) (node (node (lf 990895282450497676) (lf 963886881576763476) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1630279) (lf 16577691740) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 140748495257636) (lf 16712016041) (lf 16712016041)) (lf 3473717)) (node (node (lf 8486285992611741450374) (lf 8486403080700132130846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 8560289124092278980616) (lf 7449731087) (lf 7449731087)) (node (lf 2023651) (lf 8781541995173441486908) (lf 2023651) (lf 2023651)) (lf 3244397))) (node (node (node (lf 2751668233) (lf 878300894658461736) (lf 2751668233) (lf 2751668233)) (node (lf 93696104730989123072213014) (lf 9371981913024715604014) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 9445804899425009385484) (lf 1810525) (lf 1810525)) (lf 141304224719037)) (node (node (lf 10268893319) (lf 1008913530995081268) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472877) (lf 8486511197877514797142) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315726437) (lf 1062930883168370708) (lf 7315726437) (lf 7315726437)) (lf 3383707)) (node (node (lf 1581215) (lf 1117010364661170262) (lf 1581215) (lf 1581215)) (node (lf 48933166964745) (lf 120952453791795) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788191944845590604) (lf 14764703786) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3547567)) (node (node (lf 1044928033423917192) (lf 9150539916047970631720) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839167571) (lf 7305577262904345001996) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 8781713137456840015942) (lf 8389566549) (lf 8389566549)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 837753102903230488) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 8265006130714777223212) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215151126) (lf 8560027917512914272268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2040055)) (node (node (lf 352267) (lf 837764098019508268) (lf 352267) (lf 352267)) (node (lf 4362543129) (lf 9150593972437638709312) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701903) (lf 103363622961166) (lf 69825498701903) (lf 69825498701903)) (lf 140203773386943)) (node (node (lf 50031738740763) (lf 1144021520219095098) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114341567) (lf 1062926485121556492) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 129752707727386) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408153)) (node (node (lf 95119098552483) (lf 1117019164512288870) (lf 95119098552483) (lf 95119098552483)) (node (lf 1695939) (lf 8559982879317617229832) (lf 1695939) (lf 1695939)) (node (lf 13503584176538449985582) (lf 120959567364166) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359063))) (node (node (node (lf 73733) (lf 1144021517937393688) (lf 73733) (lf 73733)) (node (lf 130853629116558) (lf 9371954890327439704108) (lf 130853629116558) (lf 130853629116558)) (node (lf 66526426882121) (lf 130851279847436) (lf 66526426882121) (lf 66526426882121)) (lf 8523849851)) (node (node (lf 927837190347636870) (lf 1135001673426501676) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665770) (lf 9371909869724328706120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918370892693662) (lf 999877188910776334) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926620958785)) (node (node (lf 14832328845) (lf 954873077803057163) (lf 14832328845) (lf 14832328845)) (node (lf 12953559225) (lf 12013830180) (lf 12953559225) (lf 12953559225)) (node (lf 13282128667113555558440) (lf 8781650062872800903194) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424553)) (node (node (lf 3154452519) (lf 9150485864056349065240) (lf 3154452519) (lf 3154452519)) (node (lf 7315496973) (lf 122054918258696) (lf 7315496973) (lf 7315496973)) (node (lf 2105577) (lf 140752253354076) (lf 2105577) (lf 2105577)) (lf 3342687))) (node (node (node (lf 4764917767) (lf 1008913529518686238) (lf 4764917767) (lf 4764917767)) (node (lf 134702859460773) (lf 9371846805035894243374) (lf 134702859460773) (lf 134702859460773)) (node (lf 103972048137830297449857048) (lf 8191345237617185357836) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 70926889492541)) (node (node (lf 12147957909) (lf 1035923581135798318) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 9298122900026426048596) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 108861583835156) (lf 17248821469) (lf 17248821469)) (lf 17248821441)) (node (node (lf 10671579279) (lf 1026937276360065108) (lf 10671579279) (lf 10671579279)) (node (lf 12027736546106405347334) (lf 16577790056) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 8707755005684329529380) (lf 1925227) (lf 1925227)) (lf 3408183)) (node (node (lf 10920940896786378440740) (lf 8265096195010743402526) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695887) (lf 8781713103371979554824) (lf 1695887) (lf 1695887)) (node (lf 2056403) (lf 990900775847395398) (lf 2056403) (lf 2056403)) (lf 3211631))) (node (node (node (lf 79791760605869319544422404) (lf 900827139132686376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515671) (lf 7822320306140008218676) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669900) (lf 8117234003248553295886) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 139104664527069)) (node (node (lf 10671546503) (lf 1135014320561684532) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 9371981935014948159574) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 8707854076080038838292) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195149)) (node (node (lf 1581209) (lf 1026943869671735392) (lf 1581209) (lf 1581209)) (node (lf 7047028745) (lf 5460866824533992112136) (lf 7047028745) (lf 7047028745)) (node (lf 110016824868412175078228012) (lf 15972810794) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260741)) (node (node (lf 32438613270563) (lf 8412724196293774934056) (lf 32438613270563) (lf 32438613270563)) (node (lf 14430134419) (lf 8559955859918876213260) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1071977664975962200) (lf 7852433461) (lf 7852433461)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 900827138058944536) (lf 1204359) (lf 1204359)) (node (lf 103365704188044) (lf 9371846803936382615596) (lf 103365704188044) (lf 103365704188044)) (node (lf 1108007568553951430) (lf 9395585036) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2039929)) (node (node (lf 1155085) (lf 900827139401121836) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 9298276011418640646208) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 122055320911886) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881518900173848766)) (node (node (lf 10404369013426299748362) (lf 963877535526600768) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819226783) (lf 738668412200583182) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 891797394520850458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522841)) (node (node (lf 95119098552453) (lf 1135043458626453624) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794243) (lf 8117306057544056471560) (lf 1794243) (lf 1794243)) (node (lf 17114718439) (lf 130855172161606) (lf 17114718439) (lf 17114718439)) (lf 3227993))) (node (node (node (lf 2483200005) (lf 783713205909569566) (lf 2483200005) (lf 2483200005)) (node (lf 434227) (lf 7379508373079091216430) (lf 434227) (lf 434227)) (node (lf 66526963769429) (lf 891789697939456012) (lf 66526963769429) (lf 66526963769429)) (lf 16980599019)) (node (node (lf 18253725704) (lf 878300895061114926) (lf 18253725704) (lf 18253725704)) (node (lf 1126003273486450842) (lf 9371954905720602493000) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329693) (lf 8781641049076476379150) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002305)) (node (node (lf 1810581) (lf 1008916280780783688) (lf 1810581) (lf 1810581)) (node (lf 1728707) (lf 135804450734122) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 103365099356196) (lf 15638257865) (lf 15638257865)) (lf 3195179)) (node (node (lf 11745435815) (lf 9150539907251877609496) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 140746616209416) (lf 15906611405) (lf 15906611405)) (node (lf 958515) (lf 140752387571806) (lf 958515) (lf 958515)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 1116999920575774750) (lf 11208302727) (lf 11208302727)) (node (lf 9002839869819446395028) (lf 8412724199592309817390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087579) (lf 8560289126291302236172) (lf 6376087579) (lf 6376087579)) (lf 141304224768237)) (node (node (lf 117110136283269) (lf 1135002772938129454) (lf 117110136283269) (lf 117110136283269)) (node (lf 139100906021045) (lf 9150593983432754987092) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 127553281785876) (lf 15504023779) (lf 15504023779)) (lf 3227907)) (node (node (lf 14966579351) (lf 1135023663659057236) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 15973376110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 1062939679261392932) (lf 7449960491) (lf 7449960491)) (lf 3359035)) (node (node (lf 10920940896786378424328) (lf 7822320299542938452008) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16040845519) (lf 7305550241306580729868) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8560280150977884684358) (lf 1728691) (lf 1728691)) (lf 3342703))) (node (node (node (lf 110512261111941) (lf 1008913530189774888) (lf 110512261111941) (lf 110512261111941)) (node (lf 1564839) (lf 9298185932829023305780) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441812044) (lf 84671925010446) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 9445872513900345131228)) (node (node (lf 48929945329673) (lf 900827140340645946) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592315) (lf 9150621013826612281444) (lf 4362592315) (lf 4362592315)) (node (lf 1062977070778040484) (lf 9445777882225291624468) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326221)) (node (node (lf 123158188507288) (lf 1117015865977405536) (lf 123158188507288) (lf 123158188507288)) (node (lf 15638012041) (lf 8190984947447971807240) (lf 15638012041) (lf 15638012041)) (node (lf 15906726061) (lf 1062958370958917674) (lf 15906726061) (lf 15906726061)) (lf 3211591)) (node (node (lf 90068884532267570048622602) (lf 9150620980841263448104) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6241853525) (lf 6051225687487578062860) (lf 6241853525) (lf 6241853525)) (node (lf 16712114357) (lf 1071984262045827160) (lf 16712114357) (lf 16712114357)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 711652313336627224) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 7084360466799689891884) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960574963860) (lf 8559982881516640485388) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443547829) (lf 8781695135152958406748) (lf 16443547829) (lf 16443547829))) (node (node (lf 7379454317793297612932) (lf 1116999921246863400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9076653869361316282518) (lf 9298185936127558189114) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980353237) (lf 7305649321597894688782) (lf 16980353237) (lf 16980353237)) (lf 9445872510601273245884)) (node (node (lf 10330573028832560971784) (lf 1026922978950807610) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228341791) (lf 9127780360) (lf 4228341791) (lf 4228341791)) (node (lf 57731273482311) (lf 990876586591207450) (lf 57731273482311) (lf 57731273482311)) (lf 3457297)) (node (node (lf 29140078370853) (lf 1035953271707844708) (lf 29140078370853) (lf 29140078370853)) (node (lf 876623) (lf 7305550239107557474312) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 120958896275516) (lf 139104127590573) (lf 139104127590573)) (lf 3162443))) (node (node (node (lf 1597587) (lf 1008889888743620632) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 9298113870836938735660) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 103363488743436) (lf 53332287348821) (lf 53332287348821)) (lf 113643749955258445145505848)) (node (node (lf 1171471) (lf 1008900883859898412) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 8412670170690432434248) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 846754801177296910) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841345)) (node (node (lf 1269901) (lf 1035935129564659776) (lf 1269901) (lf 1269901)) (node (lf 11806492703664705601592) (lf 16577101844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500755017) (lf 1044919782925336602) (lf 66527500755017) (lf 66527500755017)) (lf 3326235)) (node (node (lf 6641602578041397330052) (lf 7822194189957278826520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634058124478226382986) (lf 1044909887320309768) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372022478413690945710) (lf 15838576728) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277149))) (node (node (node (lf 11074084997) (lf 878304192522305566) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 8486367060699206123566) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 8781541968785162420236) (lf 66526963769417) (lf 66526963769417)) (lf 17114816699)) (node (node (lf 46732801155093) (lf 954858787842981934) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311931) (lf 9371981927318366765128) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337444088905816) (lf 84672327663636) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 141304224751841)) (node (node (lf 14832279693) (lf 1135017070347386952) (lf 14832279693) (lf 14832279693)) (node (lf 1459221259950292996) (lf 1466456) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 136904835899593) (lf 127554355527716) (lf 136904835899593) (lf 136904835899593)) (lf 3375413)) (node (node (lf 11745419399) (lf 7822320294045380313118) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 8560280116893024223240) (lf 5302181903) (lf 5302181903)) (node (lf 2007251) (lf 140753327095916) (lf 2007251) (lf 2007251)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 774711504212951080) (lf 13355901063) (lf 13355901063)) (node (lf 516135) (lf 9371972905825460846638) (lf 516135) (lf 516135)) (node (lf 16846151899) (lf 8781695091172493295628) (lf 16846151899) (lf 16846151899)) (lf 139105067049149)) (node (node (lf 5838725143) (lf 900827139937992756) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 9298185950421209350228) (lf 12953559221) (lf 12953559221)) (node (lf 7047258211) (lf 8781541973183208931348) (lf 7047258211) (lf 7047258211)) (lf 3326211)) (node (node (lf 122606218043535) (lf 1026938372113596502) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047028807) (lf 17181892736) (lf 7047028807) (lf 7047028807)) (node (lf 59930565189677) (lf 12616957994) (lf 59930565189677) (lf 59930565189677)) (lf 3440961)) (node (node (lf 128105521160329) (lf 7896161319033439420456) (lf 128105521160329) (lf 128105521160329)) (node (lf 1843405) (lf 5682263784414951669772) (lf 1843405) (lf 1843405)) (node (lf 8121131093) (lf 8707908146763358076998) (lf 8121131093) (lf 8121131093)) (lf 3252619)))) (node (node (node (node (lf 9518673074317735018500) (lf 774702708119928856) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 33538124849165) (lf 8264979109117012951084) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283796) (lf 738667310608580620) (lf 134155184283796) (lf 134155184283796)) (node (lf 1040503) (lf 8781713150650979549278) (lf 1040503) (lf 1040503))) (node (node (lf 106507) (lf 783720902490964012) (lf 106507) (lf 106507)) (node (lf 3825639449) (lf 8265096213702441074752) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034719) (lf 846754799298101262) (lf 53332690034719) (lf 53332690034719)) (lf 115457138711704186634616894)) (node (node (lf 828746454143238280) (lf 1116999922454822970) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341855) (lf 16577036300) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118569510) (lf 120956614574106) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 1135032463510175844) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679555) (lf 666607517547266056) (lf 1679555) (lf 1679555)) (node (lf 69826438291503) (lf 130854501072956) (lf 69826438291503) (lf 69826438291503)) (lf 3293515))) (node (node (node (lf 872488965) (lf 1116976279800709144) (lf 872488965) (lf 872488965)) (node (lf 131404458745999) (lf 8486511174787770613804) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287348809) (lf 122055186694156) (lf 53332287348809) (lf 53332287348809)) (lf 1121531563521933496)) (node (node (lf 81605370723245044522893318) (lf 1035935128222482476) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16711622825) (lf 8265105225299742343240) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 8560181040999756775438) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590881)) (node (node (lf 12684845205) (lf 1135014321366990912) (lf 12684845205) (lf 12684845205)) (node (lf 1441222253865304120) (lf 16577151002) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 66527500738601) (lf 8781641055673546145818) (lf 66527500738601) (lf 66527500738601)) (lf 3260709)) (node (node (lf 8412526040113556504708) (lf 9150395792063801491480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 630797) (lf 108860778528776) (lf 630797) (lf 630797)) (node (lf 2105583) (lf 127558113624156) (lf 2105583) (lf 2105583)) (lf 3244383))) (node (node (node (lf 1006706695) (lf 963857191004717086) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 8486403089496225153070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297584173128) (lf 1044912086343942156) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 1008913530592428078) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738221977645) (lf 8265105231896812109908) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821471) (lf 8707601874500905631764) (lf 17248821471) (lf 17248821471)) (lf 141304224555201)) (node (node (lf 1302559) (lf 1008922874092453972) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 14899634270) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638012073) (lf 7305757420083579682852) (lf 15638012073) (lf 15638012073)) (lf 3506485)) (node (node (lf 1384489) (lf 9150485867354883948574) (lf 1384489) (lf 1384489)) (node (lf 1695943) (lf 8707863076682223829000) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 1071960072789884988) (lf 2023635) (lf 2023635)) (lf 3309933))) (node (node (node (lf 4899151881) (lf 837761898996252712) (lf 4899151881) (lf 4899151881)) (node (lf 1515699) (lf 7084387492795500675124) (lf 1515699) (lf 1515699)) (node (lf 68725718605909) (lf 5682263785514463297550) (lf 68725718605909) (lf 68725718605909)) (lf 141304224653533)) (node (node (lf 14429659287) (lf 1026919680415924276) (lf 14429659287) (lf 14429659287)) (node (lf 16980123837) (lf 9150593984532266614870) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 1071938082557329428) (lf 7047258149) (lf 7047258149)) (lf 3211529)) (node (node (lf 1843359) (lf 1117010368419266646) (lf 1843359) (lf 1843359)) (node (lf 57729259986953) (lf 135804584968280) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590572) (lf 14898937898) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178821)) (node (node (lf 1044936279962468488) (lf 9298113868637915480104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470404365078758055954) (lf 666609716570521612) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8389566517) (lf 999920069864292440) (lf 8389566517) (lf 8389566517)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 878304192119652376) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 9298023798844391161900) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511405016791359471638) (lf 8707601870102859120652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2089207)) (node (node (lf 1155211) (lf 878304193461829676) (lf 1155211) (lf 1155211)) (node (lf 8120705081) (lf 9298167925027583557696) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 108861181181966) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106334)) (node (node (lf 10404224882845061103626) (lf 900827140743299136) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819325103) (lf 1062926485860220940) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 130852219371546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424537)) (node (node (lf 125905424130211) (lf 1135033563021803622) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794255) (lf 90169080578056) (lf 1794255) (lf 1794255)) (node (lf 16040943847) (lf 122059079008326) (lf 16040943847) (lf 16040943847)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 878294296917508126) (lf 1409392645) (lf 1409392645)) (node (lf 130854635823246) (lf 8486529189186280128556) (lf 130854635823246) (lf 130854635823246)) (node (lf 48934106505241) (lf 140746884644876) (lf 48934106505241) (lf 48934106505241)) (lf 8389615675)) (node (node (lf 927837191354310794) (lf 1135014320024813612) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 855787295844221082) (lf 8486511190180933402696) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371950412022486253726) (lf 1044913185855569934) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002361)) (node (node (lf 14832607387) (lf 954873081494143048) (lf 14832607387) (lf 14832607387)) (node (lf 17248559293) (lf 1112497970618089508) (lf 17248559293) (lf 17248559293)) (node (lf 13282196222757233557544) (lf 9445777885523826507802) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3457321)) (node (node (lf 6912548903) (lf 9371846792941266337816) (lf 6912548903) (lf 6912548903)) (node (lf 1810637) (lf 127552476479496) (lf 1810637) (lf 1810637)) (node (lf 140753462198504) (lf 127558247841886) (lf 140753462198504) (lf 140753462198504)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 1026907585788018718) (lf 4765048839) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 8265096203806836424750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 8560280119092047478796) (lf 1794139) (lf 1794139)) (lf 70926889361469)) (node (node (lf 14295441557) (lf 1035935128356700206) (lf 14295441557) (lf 14295441557)) (node (lf 106115557187765) (lf 9371909876321398472788) (lf 106115557187765) (lf 106115557187765)) (node (lf 2105569) (lf 9932832788) (lf 2105569) (lf 2105569)) (lf 9482770506747171569856)) (node (node (lf 12819095707) (lf 1035944475614822484) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044231) (lf 15839158380) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 9445624768634053771300) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 10920940888539839889416) (lf 9298113863140357341214) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14966972615) (lf 9445795890026731372552) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 1044943972181147718) (lf 2056371) (lf 2056371)) (lf 3244399))) (node (node (node (lf 92919001325703) (lf 954870334661230632) (lf 92919001325703) (lf 92919001325703)) (node (lf 2023609) (lf 9371846808334429126708) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 8191020979543525720078) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664527037)) (node (node (lf 14429708439) (lf 1144021519816441908) (lf 14429708439) (lf 14429708439)) (node (lf 16980091053) (lf 9298276029010826690656) (lf 16980091053) (lf 16980091053)) (node (lf 134705812644005) (lf 8781641052375011262484) (lf 134705812644005) (lf 134705812644005)) (lf 3244301)) (node (node (lf 1843353) (lf 1026943873429831776) (lf 1843353) (lf 1843353)) (node (lf 15638012103) (lf 76974940848136) (lf 15638012103) (lf 15638012103)) (node (lf 13429788191944442740780) (lf 17180917802) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3293509)) (node (node (lf 58827831877675) (lf 9150593959243499175976) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 8707529812508821061644) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 1153042459476590680) (lf 16980582645) (lf 16980582645)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 954846693215076376) (lf 1335431) (lf 1335431)) (node (lf 129754989961380) (lf 7896161321232462676012) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553951382) (lf 891789696731267084) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926621024345)) (node (node (lf 3020005381) (lf 954857688331354156) (lf 3020005381) (lf 3020005381)) (node (lf 12953526453) (lf 9372062987713613070400) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 127552879132686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9408965512754617893054)) (node (node (lf 12550660251) (lf 1008911878976176192) (lf 12550660251) (lf 12550660251)) (node (lf 17114325167) (lf 12013649934) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8191246166121964421146) (lf 1908841) (lf 1908841)) (lf 3162395)) (node (node (lf 125905692598437) (lf 1144050654123114616) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925315) (lf 9127149576) (lf 1925315) (lf 1925315)) (node (lf 16040911023) (lf 140750776959046) (lf 16040911023) (lf 16040911023)) (lf 3277145))) (node (node (node (lf 172037) (lf 878297595452440606) (lf 172037) (lf 172037)) (node (lf 483379) (lf 8412526041208705155118) (lf 483379) (lf 483379)) (node (lf 53332287332377) (lf 8117459182130410602508) (lf 53332287332377) (lf 53332287332377)) (lf 16980599003)) (node (node (lf 18253709320) (lf 837765197531136046) (lf 18253709320) (lf 18253709320)) (node (lf 1126004372998078618) (lf 8486529204579442917448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329689) (lf 8560289127390813863950) (lf 70925010329689) (lf 70925010329689)) (lf 17249067257)) (node (node (lf 1548429) (lf 1026930675532202056) (lf 1548429) (lf 1548429)) (node (lf 1859779) (lf 12617932860) (lf 1859779) (lf 1859779)) (node (lf 15638257833) (lf 108862657576996) (lf 15638257833) (lf 15638257833)) (lf 3244331)) (node (node (lf 11342766215) (lf 9298113859841822457880) (lf 11342766215) (lf 11342766215)) (node (lf 15906480269) (lf 891787498916200456) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 129757942218856) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3391845))) (node (node (node (lf 13355786375) (lf 1134993976845107230) (lf 13355786375) (lf 13355786375)) (node (lf 9002857884217955877012) (lf 8486511175887282241582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967087323) (lf 8707863078881247084556) (lf 14967087323) (lf 14967087323)) (lf 141304224768221)) (node (node (lf 7822230218758660702340) (lf 1135014320159031342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107373) (lf 9298167936022699835476) (lf 12685107373) (lf 12685107373)) (node (lf 15772475619) (lf 129752305074196) (lf 15772475619) (lf 15772475619)) (lf 3252619)) (node (node (lf 12819095695) (lf 1135023667417153620) (lf 12819095695) (lf 12819095695)) (node (lf 8486466154191170060422) (lf 16577839214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 8707854084876131860516) (lf 16040960235) (lf 16040960235)) (lf 3391803)) (node (node (lf 92919941079177) (lf 8412616109902717845544) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972559) (lf 639588118806249484) (lf 14966972559) (lf 14966972559)) (node (lf 9224480056518695862450) (lf 8781641079862801956934) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 1026913083346157608) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564823) (lf 9298023806540972556346) (lf 1564823) (lf 1564823)) (node (lf 15101305051) (lf 7305604285601620901902) (lf 15101305051) (lf 15101305051)) (lf 9445872513900345131196)) (node (node (lf 10330428896601853558792) (lf 954870335869190202) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592303) (lf 9372081032898448162936) (lf 4362592303) (lf 4362592303)) (node (lf 1099005867797004452) (lf 90170288537626) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162383)) (node (node (lf 2885984291) (lf 1135030260728823904) (lf 2885984291) (lf 2885984291)) (node (lf 127556839325832) (lf 8559919828922833928200) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980484325) (lf 129749620555818) (lf 16980484325) (lf 16980484325)) (lf 3227975)) (node (node (lf 90068884532266470469812234) (lf 7379481350381815316524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076821) (lf 693631311247785996) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549861) (lf 1153049056546455640) (lf 16980549861) (lf 16980549861)) (lf 3539325))))) (node (node (node (node (node (lf 90119) (lf 878288798956634136) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 8264952087519248678956) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098999269653364884) (lf 8707556834106585333772) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 9445804943405474496604) (lf 16443416757) (lf 16443416757))) (node (node (lf 900812294652502150) (lf 1134999474403246120) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515577) (lf 8265042170506912530496) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344076) (lf 738668410120208398) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2089087)) (node (node (lf 10268893321) (lf 1026927929907249210) (lf 10268893321) (lf 10268893321)) (node (lf 8523341883) (lf 16577003528) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 103364428267546) (lf 61029942616135) (lf 61029942616135)) (lf 3178773)) (node (node (lf 55528357437477) (lf 1117018061242564708) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 639585919782993928) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 122058407919676) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195211))) (node (node (node (lf 1597603) (lf 1008913529116033048) (lf 1597603) (lf 1597603)) (node (lf 61026049810447) (lf 8412679162496524402732) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106603593) (lf 108861046964236) (lf 48934106603593) (lf 48934106603593)) (lf 1153058410315284712)) (node (node (lf 2080497671) (lf 1008913530458210348) (lf 2080497671) (lf 2080497671)) (node (lf 12953526425) (lf 9150539933640156676168) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 891790797451083790) (lf 122610245099679) (lf 122610245099679)) (lf 70927023808609)) (node (node (lf 1548443) (lf 1116998270033264704) (lf 1548443) (lf 1548443)) (node (lf 11806492703664705601592) (lf 135799618863124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500754985) (lf 1062934181703254042) (lf 66527500754985) (lf 66527500754985)) (lf 3473695)) (node (node (lf 8412526040113757855906) (lf 7895981166252251250712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679437) (lf 1062924286098227208) (lf 1679437) (lf 1679437)) (node (lf 17248936173) (lf 15972810840) (lf 17248936173) (lf 17248936173)) (lf 3342685))) (node (node (node (lf 11074117765) (lf 878307491057238046) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 7822320302841473335342) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 9445624755439914237964) (lf 53332287234073) (lf 53332287234073)) (lf 16846250171)) (node (node (lf 10182981044251920580612) (lf 954870335063883822) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064504365) (lf 9298276015816687157320) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 8707556838504631844884) (lf 15101321437) (lf 15101321437)) (lf 141304224751809)) (node (node (lf 14832607381) (lf 1144024265844047944) (lf 14832607381) (lf 14832607381)) (node (lf 1459221260487163908) (lf 2023512) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 136904835899561) (lf 129753378816036) (lf 136904835899561) (lf 136904835899561)) (lf 3391797)) (node (node (lf 15503581351) (lf 7896107270340352737310) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 8707854069482969071624) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 140753461313646) (lf 2007219) (lf 2007219)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 878296496611885096) (lf 13356032135) (lf 13356032135)) (node (lf 516119) (lf 9150620984139798331438) (lf 516119) (lf 516119)) (node (lf 14967070875) (lf 9445777877827245113356) (lf 14967070875) (lf 14967070875)) (lf 141304224719085)) (node (node (lf 10268893331) (lf 954870335466537012) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472885) (lf 9298276022413756923988) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693667) (lf 990873288056700948) (lf 7315693667) (lf 7315693667)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 1026938375871692886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899528713) (lf 135802303217724) (lf 4899528713) (lf 4899528713)) (node (lf 68726792478765) (lf 13288128554) (lf 68726792478765) (lf 68726792478765)) (lf 3506497)) (node (node (lf 828755251310133384) (lf 8265096200508301541416) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843401) (lf 6051198665889813790732) (lf 1843401) (lf 1843401)) (node (lf 8121131061) (lf 8781695123058330501190) (lf 8121131061) (lf 8121131061)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 878296495538143256) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 8412553061706957799468) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 8117306059743079727116) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 9445795942803289505896) (lf 974951) (lf 974951))) (node (node (lf 122891) (lf 810742500255236140) (lf 122891) (lf 122891)) (node (lf 8120639541) (lf 9150539929242110165056) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 78071231496206) (lf 69825498701911) (lf 69825498701911)) (lf 141304358985951)) (node (node (lf 1269787) (lf 1135009370007896122) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 135799081992204) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 122056126218266) (lf 131407277777095) (lf 131407277777095)) (lf 3326229)) (node (node (lf 88255274378863047984037892) (lf 1144039659006836836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794253) (lf 8707529810309797806088) (lf 1794253) (lf 1794253)) (node (lf 13503584176538450182222) (lf 140750105870396) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 1116999920173121560) (lf 1409359877) (lf 1409359877)) (node (lf 104465350049934) (lf 9150593961442522431532) (lf 104465350049934) (lf 104465350049934)) (node (lf 66526963769431) (lf 127552744914956) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315186360)) (node (node (lf 783713206178758790) (lf 1116987274916986924) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622809) (lf 8486466154184659615816) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 8707754993589701623822) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590849)) (node (node (lf 14832328853) (lf 1144019867797536832) (lf 14832328853) (lf 14832328853)) (node (lf 12953575613) (lf 135800021516314) (lf 12953575613) (lf 12953575613)) (node (lf 57731139051561) (lf 8560289133987883630618) (lf 57731139051561) (lf 57731139051561)) (lf 3375401)) (node (node (lf 8412526040113757855876) (lf 7896107267041817853976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7315628109) (lf 9127526408) (lf 7315628109) (lf 7315628109)) (node (lf 1941737) (lf 129757136912476) (lf 1941737) (lf 1941737)) (lf 3277151))) (node (node (node (lf 4764803079) (lf 963877533244899358) (lf 4764803079) (lf 4764803079)) (node (lf 93091568007182266614972436) (lf 9150485876150976970798) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103971162662587912732344344) (lf 1062926485121859596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 68727732019293)) (node (node (lf 10182981059645284720644) (lf 1026916381881040942) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 68723839311925) (lf 8412679184486756958292) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821469) (lf 9932455956) (lf 17248821469) (lf 17248821469)) (lf 17249018081)) (node (node (lf 52228882915343) (lf 1008922877850550356) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027736550504854519879) (lf 16577708126) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136904835670185) (lf 891802892078989348) (lf 136904835670185) (lf 136904835670185)) (lf 3522869)) (node (node (lf 57727112224777) (lf 9371846796239801221150) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827023) (lf 8781650052977196253192) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 8560280145480326545468) (lf 2023603) (lf 2023603)) (lf 3342701))) (node (node (node (lf 4899282953) (lf 878307491728326696) (lf 4899282953) (lf 4899282953)) (node (lf 1564857) (lf 9297996781644673400884) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 81373390077966) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653501)) (node (node (lf 10671546515) (lf 1026927929504596020) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 9371954913417183887446) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 1153002877057957908) (lf 7852630117) (lf 7852630117)) (lf 3326217)) (node (node (lf 15100797081) (lf 1135024766928781398) (lf 15100797081) (lf 15100797081)) (node (lf 7047159881) (lf 135805524607064) (lf 7047159881) (lf 7047159881)) (node (lf 13429720636300764741676) (lf 15570108458) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3195205)) (node (node (lf 1044936279962452104) (lf 8265105207707556298792) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430150867) (lf 8117234002149041668108) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 1044956066809086040) (lf 7852564565) (lf 7852564565)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 878307490654584856) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 7896107278036934131756) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215052822) (lf 8781388846397831544844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023655)) (node (node (lf 1171595) (lf 864785695783780396) (lf 1171595) (lf 1171595)) (node (lf 3825541145) (lf 9371954901322555981888) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 9530179598) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 10404368998033136959498) (lf 954868683447631936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325087) (lf 1112518859728715788) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 140747824168986) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473689)) (node (node (lf 125906229436579) (lf 1144040762276560998) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925327) (lf 7305649318299359805448) (lf 1925327) (lf 1925327)) (node (lf 17114718443) (lf 127556637229126) (lf 17114718443) (lf 17114718443)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 774706006654812190) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 9150611975841031946284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426882073) (lf 7305757406889440149516) (lf 66526426882073) (lf 66526426882073)) (lf 8523833403)) (node (node (lf 7600842271574514024582) (lf 1144008872681259052) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1126004373065261234) (lf 9150593976835685220424) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 1152999578523074574) (lf 1843297) (lf 1843297)) (lf 17249067261)) (node (node (lf 1220749) (lf 954873085252239432) (lf 1220749) (lf 1220749)) (node (lf 1153027620231151800) (lf 1466410) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257893) (lf 11006197796) (lf 15638257893) (lf 15638257893)) (lf 3522857)) (node (node (lf 6912598055) (lf 7896161310237346398232) (lf 6912598055) (lf 6912598055)) (node (lf 1941709) (lf 129751499767816) (lf 1941709) (lf 1941709)) (node (lf 1007733) (lf 129757271130206) (lf 1007733) (lf 1007733)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 1026927928028200990) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759972) (lf 9150539919346505515054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 8707854071681992327180) (lf 6376104027) (lf 6376104027)) (lf 68726792364093)) (node (node (lf 117110136316053) (lf 1116988374428614702) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953559227) (lf 8412724220483030745172) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 120956211920916) (lf 6913040483) (lf 6913040483)) (lf 3162371)) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489772093634) (lf 16577822828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255283307) (lf 990882084149723172) (lf 8255283307) (lf 8255283307)) (lf 3506487)) (node (node (lf 89464347826474012186542088) (lf 8264916056523206393896) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16040714439) (lf 9445804897225986129928) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1062958370959065158) (lf 1859795) (lf 1859795)) (lf 3285391))) (node (node (node (lf 110512261111943) (lf 963877533915988008) (lf 110512261111943) (lf 110512261111943)) (node (lf 1564851) (lf 7896161325630509187124) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861196) (lf 8707529813608332689422) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 139104664395965)) (node (node (lf 14429642887) (lf 864793392365174842) (lf 14429642887) (lf 14429642887)) (node (lf 9298023808194401697964) (lf 9372063005305799114848) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611234) (lf 8707863083279293595668) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260685)) (node (node (lf 1843393) (lf 1035951072684589152) (lf 1843393) (lf 1843393)) (node (lf 13490512009) (lf 7305541231908302716936) (lf 13490512009) (lf 13490512009)) (node (lf 15906726117) (lf 1044938474622779434) (lf 15906726117) (lf 15906726117)) (lf 3342661)) (node (node (lf 90067113590792198824411146) (lf 8486529186987256873000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 8781316788803793485836) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 1062971565098647640) (lf 16712114405) (lf 16712114405)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 129753983254668) (lf 8265096202707324796972) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108003719927611542) (lf 990868890009813004) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 113643749955258445950943288)) (node (node (lf 5167751181) (lf 954870334929666092) (lf 5167751181) (lf 5167751181)) (node (lf 12416622761) (lf 9372081002112122585152) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 129751902421006) (lf 123710025195679) (lf 123710025195679)) (lf 2105473)) (node (node (lf 14698143899) (lf 1008913531800387648) (lf 14698143899) (lf 14698143899)) (node (lf 17114325151) (lf 1044913185855266830) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 8560181047596826542106) (lf 66527500755045) (lf 66527500755045)) (lf 3244315)) (node (node (lf 125906229469349) (lf 1144050657881211000) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 74772696612872) (lf 1925339) (lf 1925339)) (node (lf 17114718415) (lf 14764703832) (lf 17114718415) (lf 17114718415)) (lf 3178845))) (node (node (node (lf 303109) (lf 810734803673841694) (lf 303109) (lf 303109)) (node (lf 1482931) (lf 8486313017503677579310) (lf 1482931) (lf 1482931)) (node (lf 66526426865737) (lf 8191246158425383026700) (lf 66526426865737) (lf 66526426865737)) (lf 16980598971)) (node (node (lf 1812111379) (lf 878304193596047406) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 9150611991234194735176) (lf 1548349) (lf 1548349)) (node (lf 70925010313305) (lf 8707863079980758712334) (lf 70925010313305) (lf 70925010313305)) (lf 17249067233)) (node (node (lf 1810573) (lf 1026930679290298440) (lf 1810573) (lf 1810573)) (node (lf 6778691657) (lf 16577429564) (lf 6778691657) (lf 6778691657)) (node (lf 16712016101) (lf 11006574628) (lf 16712016101) (lf 16712016101)) (lf 3309867)) (node (node (lf 15503532199) (lf 8265105198911463276568) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 8560181037701221892104) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 130857453863016) (lf 2023669) (lf 2023669)) (lf 3359079))) (node (node (node (lf 10134610055) (lf 1135014319085289502) (lf 10134610055) (lf 10134610055)) (node (lf 516153) (lf 8486529190285791756334) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 8781650055176219508748) (lf 14832853203) (lf 14832853203)) (lf 141304224768189)) (node (node (lf 1237015) (lf 1144021519413788718) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 9371954912317672259668) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 130851816718356) (lf 15504007331) (lf 15504007331)) (lf 3260675)) (node (node (lf 14966579343) (lf 1144030866671910996) (lf 14966579343) (lf 14966579343)) (node (lf 8486466157489704943750) (lf 17180917811) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 9445732855025110859812) (lf 16846266603) (lf 16846266603)) (lf 3350935)) (node (node (lf 128104447402121) (lf 8486403086197690269736) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714383) (lf 8117206980551277395980) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 8560289158177139441734) (lf 2007157) (lf 2007157)) (lf 3359091))) (node (node (node (lf 756688309476966532) (lf 1026927928699289640) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2023615) (lf 8486403096093294919738) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 693632413846421518) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 10330573011789929414664) (lf 963877535123947578) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592287) (lf 135805524607027) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260004) (lf 738675007189975066) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326223)) (node (node (lf 11208532131) (lf 1135030264486920288) (lf 11208532131) (lf 11208532131)) (node (lf 745549) (lf 8781280757807751200776) (lf 745549) (lf 745549)) (node (lf 15906676909) (lf 1062977062656868394) (lf 15906676909) (lf 15906676909)) (lf 3260743)) (node (node (lf 1417261) (lf 8486285994806401679404) (lf 1417261) (lf 1417261)) (node (lf 5973385237) (lf 84671790792716) (lf 5973385237) (lf 5973385237)) (node (lf 16980549845) (lf 1071986461069115480) (lf 16980549845) (lf 16980549845)) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 756688309610414104) (lf 155655) (lf 155655)) (node (lf 59927477723179) (lf 9297969755648862617644) (lf 59927477723179) (lf 59927477723179)) (node (lf 134154714497172) (lf 8781343810401557757964) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023543) (lf 8707908159957497610334) (lf 2023543) (lf 2023543))) (node (node (lf 900812294652502148) (lf 1135014319756378152) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362543157) (lf 9150485886046581620800) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 8191093037137563779086) (lf 1826911) (lf 1826911)) (lf 70927023726687)) (node (node (lf 10268876937) (lf 1035935129162006586) (lf 10268876937) (lf 10268876937)) (node (lf 4228243487) (lf 891787497708085256) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 108861986488346) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157)) (node (node (lf 55528894308389) (lf 1117018065000661092) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328519692063703050) (lf 6051198663690790535176) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 1026904287253135384) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 9150548925446248644652) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526426882133) (lf 9395961868) (lf 66526426882133) (lf 66526426882133)) (lf 9445854497302812360888)) (node (node (lf 3154370575) (lf 1026915282369413164) (lf 3154370575) (lf 3154370575)) (node (lf 16711688377) (lf 9298113886230101524552) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 8117459183229922230286) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808577)) (node (node (lf 1810587) (lf 1116999922857476160) (lf 1810587) (lf 1810587)) (node (lf 1441222253865320508) (lf 1112516661242298388) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 57731273269289) (lf 1071941381092212762) (lf 57731273269289) (lf 57731273269289)) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 8412490000317058220056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 761933) (lf 1071931485487185928) (lf 761933) (lf 761933)) (node (lf 1958125) (lf 17180917848) (lf 1958125) (lf 1958125)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 33538661720085) (lf 8265042160611307880494) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 990868890010189836) (lf 66526963769369) (lf 66526963769369)) (lf 16846119099)) (node (node (lf 10182981059645284720658) (lf 963877534318641198) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 68723570860085) (lf 9372062992111659581512) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321437) (lf 90169885884436) (lf 15101321437) (lf 15101321437)) (lf 17249050849)) (node (node (lf 14832607373) (lf 1144024269602144328) (lf 14832607373) (lf 14832607373)) (node (lf 1459221260487196676) (lf 14765416540) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16712016073) (lf 130852890460196) (lf 16712016073) (lf 16712016073)) (lf 3424565)) (node (node (lf 15503515783) (lf 8265042151815214858270) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 8781641045777941495816) (lf 6375989263) (lf 6375989263)) (node (lf 2056439) (lf 891816086218522684) (lf 2056439) (lf 2056439)) (lf 3195245))) (node (node (node (lf 1122313) (lf 878297596123529256) (lf 1122313) (lf 1122313)) (node (lf 319511) (lf 9298194936729743179822) (lf 319511) (lf 319511)) (node (lf 9224371956933029675162) (lf 8781713105571002810380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719069)) (node (node (lf 10671562903) (lf 963877534721294388) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 8412724221582542372950) (lf 12953559213) (lf 12953559213)) (node (lf 6778806309) (lf 1044916484390453268) (lf 6778806309) (lf 6778806309)) (lf 3547567)) (node (node (lf 1302681) (lf 1035945575126450262) (lf 1302681) (lf 1302681)) (node (lf 57730333745223) (lf 1112518863621029958) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792429613) (lf 720938) (lf 68726792429613) (lf 68726792429613)) (lf 3522881)) (node (node (lf 1044936279962468516) (lf 8412670153098246389800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 123159128408264) (lf 81373255860236) (lf 123159128408264) (lf 123159128408264)) (node (lf 8389566565) (lf 9445777909713082318918) (lf 8389566565) (lf 8389566565)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 878297595049787416) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 9297996777246626889772) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232775721031) (lf 8191093036038052151308) (lf 52232775721031) (lf 52232775721031)) (lf 974935)) (node (node (lf 221195) (lf 878300894926897196) (lf 221195) (lf 221195)) (node (lf 4362543145) (lf 9298113881832055013440) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 1071934784022069262) (lf 53332690001951) (lf 53332690001951)) (lf 141304358756543)) (node (node (lf 32437673615379) (lf 1135014320964337722) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953575599) (lf 1112516660705427468) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 127553684439066) (lf 131407143297191) (lf 131407143297191)) (lf 3375385)) (node (node (lf 88255274414894044026257412) (lf 1144039662764933220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679499) (lf 84671522357256) (lf 1679499) (lf 1679499)) (node (lf 13503516619794991923246) (lf 13288276038) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3162451))) (node (node (node (lf 2483101701) (lf 1135014318682636312) (lf 2483101701) (lf 2483101701)) (node (lf 130854635823270) (lf 9298167914032467279916) (lf 130854635823270) (lf 130854635823270)) (node (lf 53332287348761) (lf 129751768203276) (lf 53332287348761) (lf 53332287348761)) (lf 2056315)) (node (node (lf 927828394254614662) (lf 1116999921515298860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33539064422427) (lf 9150548940839411433544) (lf 33539064422427) (lf 33539064422427)) (node (lf 9371954918371161129118) (lf 8781541969884674048014) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889394241)) (node (node (lf 12684845197) (lf 1144021520621748288) (lf 12684845197) (lf 12684845197)) (node (lf 17248559295) (lf 1112516661644951578) (lf 17248559295) (lf 17248559295)) (node (lf 66527500509225) (lf 8707863086577828479002) (lf 66527500509225) (lf 66527500509225)) (lf 3408169)) (node (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 6241755149) (lf 120955406614536) (lf 6241755149) (lf 6241755149)) (node (lf 2105581) (lf 130856648556636) (lf 2105581) (lf 2105581)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 1008893187278503966) (lf 4764852231) (lf 4764852231)) (node (lf 103915996881045) (lf 9298059828740921819182) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 1152998479011446796) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 70926889492573)) (node (node (lf 117110136283283) (lf 1026927929101942830) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723839311917) (lf 9150548947436481200212) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843421) (lf 103364025614356) (lf 1843421) (lf 1843421)) (lf 17249018049)) (node (node (lf 10551960982613777367054) (lf 1026937272601968724) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12027664488512367419398) (lf 15570722920) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9150634525732254580904) (lf 8191246171619522560036) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359031)) (node (node (lf 10920724715757726105608) (lf 7896161313535881281566) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1958095) (lf 8781695088973470040072) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 8707908141265799938108) (lf 2056419) (lf 2056419)) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 900812293779554344) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515687) (lf 9298023803242437673012) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715726983244) (lf 666610816082149390) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304224522429)) (node (node (lf 14429642899) (lf 1116999922052169780) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971885) (lf 9150621006130030886998) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693605) (lf 8560280123490093989908) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 15101075615) (lf 1144031966183538774) (lf 15101075615) (lf 15101075615)) (node (lf 5973286921) (lf 1112518865231642718) (lf 5973286921) (lf 5973286921)) (node (lf 13429788191944845393964) (lf 15838576682) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3227973)) (node (node (lf 32438747504683) (lf 9150548923247225389096) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698602707) (lf 8191020978444014092300) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 1062970465587003480) (lf 7852564533) (lf 7852564533)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 900803497686532120) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 8412616112101741101100) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976533143) (lf 9445471633052583362572) (lf 122609976533143) (lf 122609976533143)) (lf 2023639)) (node (node (lf 1269899) (lf 878307491996762156) (lf 1269899) (lf 1269899)) (node (lf 8120639529) (lf 9298185939426093072448) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 120955809267726) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881521099733975230)) (node (node (lf 10404369013426501148682) (lf 954870336271843392) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325179) (lf 738668407637180430) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 8781496940485470027802) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073)) (node (node (lf 99517413531813) (lf 1135043454868357240) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695883) (lf 738665111585325064) (lf 1695883) (lf 1695883)) (node (lf 16040943791) (lf 129755660517446) (lf 16040943791) (lf 16040943791)) (lf 3211609))) (node (node (node (lf 106501) (lf 878296495940796446) (lf 106501) (lf 106501)) (node (lf 1071961176664227982) (lf 9371972904725949218860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287332425) (lf 8781496932788888633356) (lf 53332287332425) (lf 53332287332425)) (lf 17114833147)) (node (node (lf 1006739465) (lf 1144021519279570988) (lf 1006739465) (lf 1006739465)) (node (lf 9224227824150620029082) (lf 9298167929425630068808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051161) (lf 8560280120191559106574) (lf 53332690051161) (lf 53332690051161)) (lf 141304359002337)) (node (node (lf 1548437) (lf 963880284506996808) (lf 1548437) (lf 1548437)) (node (lf 1630403) (lf 2023466) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 846766893926006820) (lf 16712016103) (lf 16712016103)) (lf 3162411)) (node (node (lf 11342766243) (lf 8265096191712208519192) (lf 11342766243) (lf 11342766243)) (node (lf 1679501) (lf 130851011411976) (lf 1679501) (lf 1679501)) (node (lf 958563) (lf 130856782774366) (lf 958563) (lf 958563)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 1116979578335592478) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 9371900848231422787630) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241869851) (lf 8781641047976964751372) (lf 6241869851) (lf 6241869851)) (lf 114852675792889672658419772)) (node (node (lf 14295670933) (lf 1116999921649516590) (lf 14295670933) (lf 14295670933)) (node (lf 12685107381) (lf 8486511196778003169364) (lf 12685107381) (lf 12685107381)) (node (lf 7181492323) (lf 122055723565076) (lf 7181492323) (lf 7181492323)) (lf 3195139)) (node (node (lf 10671546511) (lf 1117009268907638868) (lf 10671546511) (lf 10671546511)) (node (lf 7896134315035445444742) (lf 15972810803) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 999889283538681892) (lf 7315742763) (lf 7315742763)) (lf 3522871)) (node (node (lf 10920940896786378440712) (lf 8412490009113151242280) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893165199) (lf 78074720927756) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 1071965570348023878) (lf 1859763) (lf 1859763)) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 1008898684836642856) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466535) (lf 8265096207105371308084) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043788) (lf 8781316789903305113614) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 139104127525053)) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9372081019704308629600) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 8707908119275567382548) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293453)) (node (node (lf 15101075609) (lf 1117015862219309152) (lf 15101075609) (lf 15101075609)) (node (lf 128106595147913) (lf 630578720528236552) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484331) (lf 1071960072789655594) (lf 16980484331) (lf 16980484331)) (lf 3162439)) (node (node (lf 90068884478223274941366282) (lf 9150611973642008690728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973385299) (lf 9445399575458545303564) (lf 5973385299) (lf 5973385299)) (node (lf 16712114389) (lf 1062977062656868440) (lf 16712114389) (lf 16712114389)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 963853892469833752) (lf 1335435) (lf 1335435)) (node (lf 129754989961356) (lf 8412670155297269645356) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553853078) (lf 999876089398771724) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 113643749955258445950812216)) (node (node (lf 9887797121270128132100) (lf 963864887586111532) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416622745) (lf 7896161336625625464904) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 130851414065166) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841401)) (node (node (lf 8043618172539877081226) (lf 1026926277485690944) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 1044913186862333966) (lf 1581121) (lf 1581121)) (node (lf 57731273498697) (lf 8781541976481743814682) (lf 57731273498697) (lf 57731273498697)) (lf 3277083)) (node (node (lf 125906229502117) (lf 1144052853146370172) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794187) (lf 990866690986557448) (lf 1794187) (lf 1794187)) (node (lf 17114718383) (lf 14898937944) (lf 17114718383) (lf 17114718383)) (lf 3195229))) (node (node (node (lf 9463472261) (lf 878300893987373086) (lf 9463472261) (lf 9463472261)) (node (lf 1532083) (lf 7379562416274619760686) (lf 1532083) (lf 1532083)) (node (lf 48933972287513) (lf 8560181039900245147660) (lf 48933972287513) (lf 48933972287513)) (lf 17114816747)) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026805) (lf 9371972920119112007752) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585320401457348696) (lf 8781650056275731136526) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249067201)) (node (node (lf 1810621) (lf 1035937878545055816) (lf 1810621) (lf 1810621)) (node (lf 1459221260487196744) (lf 13289021510) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15638241481) (lf 120957285662756) (lf 15638241481) (lf 15638241481)) (lf 3326251)) (node (node (lf 11745419427) (lf 9150548914451132366872) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 9445624753240890982408) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 140753058660456) (lf 2056437) (lf 2056437)) (lf 3408231))) (node (node (node (lf 11208351879) (lf 1144001176099864606) (lf 11208351879) (lf 11208351879)) (node (lf 466983) (lf 9150611976940543574062) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 9445732841830971326476) (lf 16846135515) (lf 16846135515)) (lf 139105067180253)) (node (node (lf 2080579607) (lf 878304193998700596) (lf 2080579607) (lf 2080579607)) (node (lf 16980091067) (lf 8486529211176512684116) (lf 16980091067) (lf 16980091067)) (node (lf 8634112179769926238370) (lf 140747421515796) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293443)) (node (node (lf 14966841503) (lf 1008923973604081750) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 17181335680) (lf 1646665) (lf 1646665)) (node (lf 1126030764565946594) (lf 9445777891021384646692) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3375425)) (node (node (lf 101716168319113) (lf 9150485872852442087464) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101190345) (lf 8190993956846249820172) (lf 15101190345) (lf 15101190345)) (node (lf 8389599349) (lf 8707863110767084290118) (lf 8389599349) (lf 8389599349)) (lf 3391859))) (node (node (node (lf 900803497552822404) (lf 1035935127954047016) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1368215) (lf 9371846811632964010042) (lf 1368215) (lf 1368215)) (node (lf 15101305045) (lf 8191048001141289992206) (lf 15101305045) (lf 15101305045)) (lf 9445872513899808129212)) (node (node (lf 10330573028832560988180) (lf 1008908580441292858) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523358271) (lf 9127223304) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021611172) (lf 8117306067439661121562) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3375377)) (node (node (lf 1351717) (lf 1144037459983581280) (lf 1351717) (lf 1351717)) (node (lf 876621) (lf 9445363544462503018504) (lf 876621) (lf 876621)) (node (lf 16980484301) (lf 108864268189756) (lf 16980484301) (lf 16980484301)) (lf 3293511)) (node (node (lf 33538124898341) (lf 9150368781461153497132) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820693) (lf 7305604284502109274124) (lf 6241820693) (lf 6241820693)) (node (lf 16980549813) (lf 8781650099156684619868) (lf 16980549813) (lf 16980549813)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p25840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184471c4ec79d2a092a72ac2ad1c7125a66b68c9b044a36f242fc09510bd24962468d9e90bf359c64a82251b49212e2a4876c90730be417f88410e9a217a40dc7ff0ff9200e74f89248edb184415586268de311640a681148daf1fd43b644918dae0254650809318662d8c0078017016e2ee437884911b4e200c0b683191d8e01f2401c4c9001e005c04a8173100601f403f881f03720dd442b822d086a09ec20f884a892302543788231012630cc65080b717721b5c6b9839f071e0e5c40d83e7109e16a475a85a706be0dd46df84af10be370c6cd8db9092212341d882090aae13a42b6804f069e1ddc3e246f1812630cc04a8ca10dae35cc1c783970de208946e2883907ce16a42d3835f1b7e370c45dc3b10412155c274856d006e39741a14839812a32840498c33016e2ee4007801702e60f9403f46f1907205ac40d46d7812a32846b980971a2a024c619839f071e02241cb814b029a36e405b80a7015202945dc84c907ce0dd425784ab06be366c3a6840d1d6a00dc1d5834f11761de408787f50de21b5c04f81f10015206e0b3881b1b4d257e08a882b9c4e1bba40dc0951942024c6198ed716c6003c00b807f00fa207c40d882312ee110421a894b1db6257a40dcb63001e005c03f807d103e206c415481f8a9a395240dc00f002e01fc5b18447085a10e440f8edb103520ae007801700fe2d8c415842f087625a44aa8edb86ea03cc76cc3ed08393b5e05b8bb89dab0d043fdc6f90eba1dd23b3c7670ed21fea3a3c7eb0e8d3b4e061824a8eb31ffc3ac4ed184da079a73dc5411cf53b3e29d81bc9d9b025c765c2d91cdd06f60de85149d9318442a286268cf317ec2bd86789d8f06e41164ea38c120a347514ec58636167c11bc1b9046d3b0e30882ab0be615243134eb98a921f72752c5fb1d4924b60498ea692370a8c18883348817246c20547919d761e4248dc91b125925662ef85e312b11d3618b8eb88dcf1b9c3a6424b8472092a760c6130c6e1a4a75fc06d1d593af611e82e5053617fc12b4ebb8ffe1f92756c2970c123ab2399c7db0e653ae604b823f0c860aea4bfc5810cfd24b649686b112fd3ade3b1899f8fd61fa24bdc99f12fe1a7c4bd499f8d561a944cf4eb5812a3ac2759c1010dca1fba12dc23d04b5246e35286a712353ac62cf82309d37025c11f8e9a9d5f18dc33d4ead83ae1884755c7330fb61fb2754c23d0536095a753c581043d3a962bd867a90ef21dc35588849d4718841248ea18e8a1f9a74fce9f12f61ab448d4e9f8d561ac44944e7b8bf615ec27a85cf0cf1220673d88808cfb17fc33e4e9d8dce1d9a389c7eb0e253a6e18682b29d3301a408047dd8c2217e415086268dd31ba43ee85ba9d2f1d143884b878186061c5c34e958ec21d163fc87449d27190c34b474f8dd21d3c13447318fd61cc23dec7ff0f793a460e2859b0a2d3a3e38987eb0ec53a3614a81d702021ccc3ed87148dcb1b9438b4e8b8c7a19e2744c23f0c26190c2ed4255847a095212cc23d04b13a1e04a8b81173608945db4e7f812639fc742ce851ade083c60c4e858402080c6174e83812635bc60c8e818422358a440c9851102007c00781a7115a061473fc0931cfb351460482091a6939ee049801f001e087c10e81a905c20bbc4928e798d5e265a73bc7ff0f2108ce31b8694846308c413c82329ceb39c40624e73855203ac0854e718ee21c2e3ea870a8d070fb42034253847a094a33fc6830b7e19fa737c23f0c7a0ae2736c61701d60fb420d4e6b8c2217d44dc4e69847e0aca719c6111cd127be2fe868089ff0bec19482691c661d7a26ec61113dd070630a81c109ba144a27cc4f90b8213fa638c3f907fa31c2734c2ab0bee18aa733ca25085a28a2732c60109e9398e50886a7146139860228e228f871dcc29886e18dc21f0a72fc093042a0eec02280a09cbb1f243b7c7e30edd396e13c8334882b183c20a4e59854e18b23cbc76d0fea1e5a1acc33706b1395e3088e55855618b2205c99b12ee1aa449241ed83da09ec34c44038806170c2054e538b7e174420041ed8c26106c2e8869283d307a413781ec93730aac31549b7936e26e44df84231381394606a840693e70ab431649ef855a18aa4f4ce5113de27cc21189e89ca339444f6842713c93946216843913c526de4da89bd084e26da4dac42d087226d2727c095016139360e284d90a25392e2fa86249c93025405780b1010201fc079831905523872711c0931c451b6e1a1876f0db61f242b641f7812207da39bc7f30e6d391e1d484e900620d0a722c3a909d215b2721c6f51c831f543d14e3f875213bc01e83428e7b1b8439e4e3d8ab60e8a39cc7f50e7138ee23283a29c7317cc3144e378ff21f7a3bbc7f30eed38d600d801301011d0e13487431c671ffc3a74e318dee1b843e5856c9c5f1cdc3f986ee9c5b0c641174e2b83c2020235bc31d0c6e1ada37dc7f30df538a608282829c4f1fcc38d4e258f961ebc37b4e23876e0282394c7e30e5138861e880b09c3f098413283248f6f1ee43db42b185f208ec0f782c1056110461f484108d6f184c25186b70d2d387630a81bd0505386e18b8643056d386617e83288b43184c2d08e17838a146270ac1bd0a25384e143823903120b2c1244e1181d6106a577c60d0c1e2bba707c4d50a0d06660c88199004d26ae14382911355) (q (ReplayFast.packedGroup 6 0x104630784108c3f182430f46238c12188a30ec6090c39188630486208827183c209468b8c161a2a344c60b0d11044e04781128233023c08c4117811e045a08ac08f0229092611c8248849b08e412640ab811a02aa04fc08b013d1d7611f8ed68e6b1da439a47198ed21c6236ec7eb0db91b8e3ae86e28e7f1d7439f47238eba1c8a386c75d0e191bf63ae86fc8f071fd43c147958f721e52381c7db0e051e9e3fc87de8f371fe43fb47998ff21eea3adc7f90eb51d063ff87408f1f1f543cd46d98fc61b623c5c7e30f311dee3f1877a87d71fcc1f547538fe61d4a36ac7f30da91e263f987ce8f0f1fcc3d345bb8fc216ea1f5c78f07d50e1e3c483868f0b1e1c1c347838f0a0e1a3aac78b070d1d4e3c1838684d31d5413446dd8ea609a2005c6dd00151b8e371800a8dbf1b7c00546d98db2002a36ac6d500153b261b884e900621b6e1d486da9cab184472a48418d9e21020dec61503793b0e30a8ece91ab0fc446a42338c2608ca748c2ab1d91396630a8e9092371afc48d4e4b8c22392a726c6111cb126e630889b89c8f1854726411f812e047a710c3711c8d0d7619b835c86ab0cdc1aa40ad812a02b205ac09501691a4e309869293570a4c4d542bb847e0aea15cc23f05711a6e309869a8d2b184c34a462b8c2218aa313c6110c4d189630886248d33184c34c40bf848602fa12bc23d04ad145630a85149c2f185470b45198c2a1462288c6150a21384e2f78e129c2b185470a45138c2a144a28bc6150a2d0d5e19b835689bf0cec26f40af812a02ba708c0951c41028604980a09657185c70844198c2e1062210c6170841106e30b841a883f185c20f40b187ba02c22e6c5cd165539ae1e88e309c6f1b04761483985fa20e22a2c5451cd52bbe3048aee8f5b1f543d6495f811602f44af809e8dd71b5c37547d788be3be23e5c40f070e0d3c3c287f50ef11ebe3d787d68ea3022c2ab82090f951bb634385908453011c0d341ad80ae016414140878eba1bb2042c085001a021a0d2c2690b7638dc3a84013835a004c0d240b1812a017c11480b09df717ec3404ef988ba176a77bc1e305053bd639e87208eaf09a43b487569de70ce41d14e1b847e386a778c91d125e1a9449347a38f461f543b84eef8c821a5a15bc23f062a0ada4f9c61113e53bb611f82b6856b08fc15a441d8c2e0ce420e4eeb88c23ba630b841c8fbf1f7c2dd4ee78036069a772c01d07451c1e3fa87069dc706e41174ee189523a1e30b80f308391c263f187088e371c6c3f9876a8f271fac3c944b3812a12cc25580af07da3a1a76cc6171db102ce04a80b29dbf12f456d4edd8766133c1f346918d2212ba76dc0430212077c0434ed78c7a0ad275dc33b0bb53a7e25c84749d27041c03f46f98eba1be23cfc7f50f3d3a1e02e841c9cf3116c2574e31812a015405744b38c2e184c2594e25871a0e2459bc6170c2612a2595c2770bae144a3e1c7c306851c7e3ea871e8cbb197433485da960b090c1208026933738942b7435b866e3874141835906b606dc1cb83d3004e0fc420d497b82ae056c14149098366383a3e5c3b1006638c404f44b18f5e1f2a256c4b1072612b22cec395073a12aa2cac59d0b2a0e8a46ac0ef0835232630983171d251a5e3098696910308f4068829f04ad21de04b82b3847e0aca401c8031d3e39e44bb485784e209b40b2478d8f1a0e1a159c315056518a63088628904704fc19a481f8c22207a38bc3ff129505be0b8838f072e05d41f3816f0e2e124404b80951082208c0b4887712ee215c350899b0e9a3ad448488d5014e31e464482af03de324417388ac90ef0254355897b109e3ad446480a7192a186c64d4823871e0e5c1f380950b520de42d6854b0a7e08c444086ab10ee208c46488d980d23a1a440c88112ed21063088b2a907b02dc5d747e9816e2ed20b7c7e902de05a4049809517ae025c5fe839f072e216c0a680a71856236475a84ae82df024c04a8bd7012e2ff4264816f1856053442d47e982ea1fa438b838f072e02541f3883d19120b54173890d116208240f78c9d11b2169c118483d8662124405b8841160a20f44cb4b05960a2cae2a38e58908312441bc883d132e18b6308862c907b25ec75a88d9014e05a442d47e98e2e12441c78093072e02540ba83e7107a2cf46118c91016e2ea41bc8d811cb21fa46c3483d9d36243404b8093107a2ff41578c18907b0e3c1cb817507ce3a6c48687170922003c00b8095107a0abc6448b37016e05c45cd807d103e246c4bd8996907b124404b8095165631e405b8b8f06f2342472c8d0f0fd3186c4cb471786661fa438b8093108220f4458484186663a6c3f4871710822432741c0a703de3222420c0950b5e16ac741823103de23623f4c093012a308c6488d630b5e16ac10f8d890462362c10487e88e2f05a438b483d8b5e087a38bc333012e024c04a817502e21c5c6808c7917fa08142d585af0462344c10f87e9844a222a38bce9b0fd23aec15787170d9e242238bce9b0fd2177c38b47e98126003c00b809510820b1c16482af107a20d46448c190432065c05b807d17351c5e3048e9b0d3a025c0498ebb055e23fc40880df088e0a6430f87e90fde1fac3dc87b50e2e03fc060814908d2130a75dc39f072e0254644814d1ad61afc25747fd9d761ff23e3c7f50f8d25a604a89689c73) (ReplayFast.packedGroup 6 0x266a809c23b06061d5a808c1b30a1313542844fb786de26d23aac5571d911c7e0478557040e0abc1c387550e3e1cf408c80091f6d403e1d58037068140360268350a01713141f350098682401e3d1846ea00b1dcc2588568a00703cc20d50018b821022723c5351c8d3f061db8fc09fff0e341f34fdd9fba027a7fec15d0fc1277e3b7833e84c30a2c4ef410381c6104207ec10304c203f27a4c28d0c3d018e0318f48951b2a3421e843715212a1621c8a84951b2a2c2218a8c9ff7186c1b68aa49ff307447fbceab0c413fd6397824c9fe714ac75641a589aa06927f8c06107ae0d5a7f7c0eb1dd13d367a6807c9f9f0f0c7e74fed92f639aa7f5c40f06c22a7a7c1c3d1015d3a062758ce69b9f11042f1861e9afb128c6bac31d0d3134de7748f83083533de67b8d7d042235d267bc209040a373a415c0bd00660464415809e942708144e58d6e940f272c61182071831280e10782091a6d28065008a13140e0afc5074a01940228241638a0294030b0c1668a009397082474049c781ce05924dec0d513792716655814d1a3915ce4e389cb085a2712074c34b1ba5039607480e5004d15ae2b5837f0ae530461fe8cf693831fec04f49bf81de009a4dec60504b126c66c4820b1a8926be60884ef18c126b64de89ad137e26bc21689b0937f10d42178ab4935b26f455589ad088e2aba4dec9c11fd626f422189be9fd711242228aea938310ac218843313811b9e37385ba9fd306c427f4fe7809e0f0c0554f738bca3dca7f2c5eb0cad3f8e027804b17553f865a18b4f06ce2cfa4dbc9b70f723f7e7ef842f08522b627efcacf08762baa3dcc4410f7210d45654fdd9c8611c276bc0911dad3f6e027835081e303c4073807e9fb3390423c4fd787a20f9a24dc68709353f56390873d03f13f4e3c3876a93370ec44cd809e9fa3103c7e7c04f069d3f36232815509553f2e3fc80cb058e11da7e4c65508ed3f1e22b8f069f8b0fec77e4fc38f4611da7e0c37507cd1e9639187a49f7f1bbc04f4fbd86821e8c2384fbb87a205440574fb982a239aa7dbc55703f53ed62b287529f6700c41b78f229f63068c0d3853d0fb93ebe34c869304da16fc3144fad8a9a26e27d5c59b038a144a7d4c027160a06fc141463b81be040231cc6390c760e8a344c3090d1108ae28e876882b708ac0ad80b29f4f0ddc02d850c9f4b1794310430d861a3bb2792c0611e493e8e2f48291059a3b4a7d0c6b50636167c1194f9f85fe0c927cec5950d293e6e21384109f330bc44404abd8872187a55dc5ff1101277e06180fe93bb046c15b49db9576277c4ee851d13b52aee55e852b0a4a2aea55ecac10a422af27cbc2fd1f2b1ab41498f938c3e3a7e75b83248f33115474f43d988b60f641d145318a621b843bf459d863a1a6a1cac3950b3a12a418e86948e5f1ccc3a444f183a21cbc278475d862a1d72397c7990e5d3e4622b84709f1f0e1c720846e9ecb0d3c7b2842f01893e361ed815d015d3e2e77e84551ecd3e262ea855e9f0f03e40624f858fea154c7bc418d82f606327c1c3d306b13dde3018f769f033c5c08c4f7f8c7a3bb20b1c163015d3df601e84ef068d3dee2ab87529ef31dec3c24f77833e09527bac40d06ad1f7e1eb805b0fbd3dce146861c9ee313a436d4f6f87520d027b6c7870f393dae32183170d293c7601d8f1c9ed31e3c3be4f679c820e1a7b2c43708460d3a7b1c77b0e39002e38f800a9ec31be404f4f5f81e6107a3cbc3410f2e113277bc1dd1ded3d762fd84f69eb7155c7224f59878a1d4a3efc3570fbe0d627abc29f04ad3ce679c809e9eab0c4c15a4f5387e23ba27a8c45b0909045622c811483ef15640fb47f587821fd27a7c3170c860ad27a6c01b03513d2e3a7872d03ad3d2603282829c77156c04b8e3a8a1b0f542864f47897211ba7a2c7090e393cae2fc8f2a9e8705343ed4f3b881e3cea7a0c50515593cfe15181e69c6305741ed8e309e7b0f74058897b1c613cee1e0850506993ce63fd83429e6f02f43784f3584023922799c77b0f413cc6207834e9c9315640bd8e489e5f1e0c3d44f2d8baa106a787c3c11e1d3cae1508628845308a412b4f29881a0d3a779c6710cbe1f5c77985da9e4f0c4c3ae4f1d874e3c72792c3d71c9d3c8e1fe83409e430d8c78fc4eb06853c761ff83409e370c5c321869a9e3302bc02e82829e2f1c7c1c34e29821238a277ec4551df93c561a78f139e220d02787c4eb06c63c3a788c7770ed53c3e1a185050ed61ddc1a84f0d89321eb43be4f039e063c1a751c03b1d453c2e02d807e9e1303b407880269e0f02f408a4f0587fe00ec1d685650ac611dc3d189089e071c6c4844f0182f607da77fc7ff0ed53bf625b84709c770f6471d4ef980b6009a76bc5570f051b8e371878c9ca339440fb4ecf835a01f2751c56d1cba2422728c73f0f19392611281f68eb71d6c3b04e0f88aa1e324dac3f90681257e019809e92130ffc1a347ff88ae1d4a3fcc4570fef02f408c47f58a0a0d423f9c3510b1e1fae3d7877e8fc711643ed450d8a1a0d623f0c3d700c202ba259c3db09651f7e02a8e488fb700cc4af47d58bca3a8a348c3d90d211bc604786f08f9f183448447bb8c0a39420f6c61303d91ee622389b483eb02440fa41fb812207ea3b4c60d1c1d142630685088a17183428545078c1a141a0fcc09103f1))) (q (ReplayFast.packedGroup 6 0x8a40094f3186c61fd2793c1e101093c1e22a84989d9b12e424d4ebb87f20d848074eb58c0613d2127c3cb06ea3b72023c047049d3a8610b80a09d3714142c74e959e0e0ff438e876f201d3a4e0208e929c57010c7154e8f855a18a2741c3cb06ad39fe2828225149539ce1e983a29b9f1ca439d4cb587f23bf2646c3a315770ce475d49978bee18924c6c455077e1d4a4c4c4a30d2d2616046804f06ce3e124b8c16d00fd25a622a8f5892770f3481842dd85ba3c9a48fc9631d423dca481c08f055e15647c048eb877e3cc246cc60501aa3d5a1cfc0d1073d23362f0852b114f0a5c30e485b8532373a07ec06901f90446182811090a701ac08048278bbe187a3b3c06f03ad195e2fb8fac8c6706c40e845a58bd6092a1d0c2930bbe0b0c31983250ece195a0b7c5bf0c55022604485af02de209c4c2416f81120e844c4816f123e1ab42d243a18742022404a8581114e214c48f86c9092216b42d3885b04620944466861b12d1214e2c088a710a616962d78490874302241d088d9130a16942c089890f36247c35684908f3716040b745a58ac21a7433685a50f360ccc48f479b812a08c446689890bbe0af414982fb06461d843cd82db0cae18cc48148d987420af40448561104e1a7433689890d9e1aec48f898d05fe18c4193876105da1e6c7f288ea904f209c43dc5491cad209e007801710f6209c03e893b0101209e04480950b5a169c4f98231104e236446643a181120e841c785850cda19cc4b889850b5a18924b8c8a701120e841c785850cda124442982eb123d214e04a86b10d4e25c44c6874d1d6a1adc48188cd1d06214a4b1c5e50491256614d89558bfe09524a7c6c5054e38e249dc54713e524a622389158bca3d22456c5f30c4921be18d869890bf1a8c318868a8113217c48f817510be247c044838f01260e5c1f3886f043e0ba40b7486f90de152c2d986c902dd21be453801f001e069c73f485f8112025411888cd05f6022400f800f10be245443788ad034d21be044891502fe0e3c049801f001e0e5c437869d09a616c44b883e7125223ac0d58287043e0ca415e87630e8e09242ee85e513722612494c929130a17e44dc4929885a10e42238963129e209c06a807b1ce521be248886f1e56261435686a70d6226244c6897109923b02437c91502fe024c00f800f11d60a1c43781ab043e0af41908e95049124560498e7f043a229a437c5dd0bca212c4c24089811216ac04985a9043e0874248886f130a0bcc17389890d5a247a456c093043a087c00f800f110b0bb40d4486f803e003c7958e57035102262d585a90111216e0498c2d0922186c6134089914e0e3c00f800f072e21bc4b883e710b6247c4208171130a209c2238089035639fa42dc8a7003e003c73f8491034e1ac442d486f801e005c1f28173127601fc413806b10d72eb41b68bb290b7207c4c2484f806e3dc241ac2ff0e8a1d8419241f98e6e389c0fc81f5070a002408c48179d1e03f2044c0930112309a408c20104123562403c5df1f291c5e31a868a8dc70a74301819d04b109466b382051b01044631a84930d1502a62fc80a8821f0a8412b40a9854218aa052c2a10bf20952044c095192a029405b80a903fa359c1048201175a02241d0838f001e005c03e8da31a7a06741788584815302dc5d68089001e005c03f807d06be0de41ba8da11b1e013c1e180370756027c37786f30eee1dbc3fa8fdb1e420d0c6d28d3d0a3a16ac0cb881f115902966c080a5040a359a052c0a50112003c00b810f022202a403e81f3816e2eb2088c11111220abc6b34111812e21dc73488350626029c445410f814a022404a8c8d055e043c05488910e9a3a6c7668877116a225445886a3196a134c0bc410f801e005c04a807d170a043c034806d102e204474d887707ca05e2087c86b100e3a6c43b806b02f20f9443740a98126065c10c40a5812e342204ec60501ae3aa2044c0d10111026e1f280808113025c1cf8d0905da0b5c0b9816710b6213c088810f0e2e022400782511146027404d8885014a02a46b381f183e207cc3714885812a3252427c00f04a2213a38bc39f027e05cc0498c4717d6003c12884030e2d216e007825111fd0e7e049809702e60e7c0a448398412200e1d8809e84a303441cf840301a20a7c0b88167073e025c049814905e20bb4128825905ae0af41c7801f072e0f9c48a81a70a7e36743158803107225644aa846d132d20e641c885b125224344cb888506060a3c7c9491580f64122128c2bd07420e3c2ee85f90c0609442c28d9d107239fc458483988da24544aa88391f290e7e068839f071e0a7c09f825715761814242475189d21d42825c76f0f0941260498095208f309c822cbad016e3252821c33706723fba820c5f709b940fe347815f095d40f64f98e57010940ee03f854b00f919d633a85daa06f116c1e69036a07301840135037898a12ba81ac045042602822d1c39b0b4540ce0a580b2a06313241f3502f853e094a816c05b010140ae02787f4a0530fec22650278a7e13e2773c6a9150d07060068ee68037006c0e08358a01b0f0480647d98b1e1cfc3ec502587960dd402d8358a047186c552502181ee12d40bc501f80aa384280ec03f1c451c86390901b8e7a07ea80cc2af0231093e12781a28a1b01842865017851a093280ac6550aa6) (q (ReplayFast.packedGroup 6 0x9d4831822f0722393a1ebc06107ae0d62005c17b055e00e405e800b0ff14446232823f0486444288bc1cd160144561128b34a073081459a455b812a0904121833720710ee62ad83b907b1444e2758b30a223055408f510f9662080459a510d8bd620d641a8248a2170904121910980ee01cc013418f82f600e40c74ef98482090c19b8ef8a09b11948264de39bc6303a3e7c3b104221f3a883c41b1f1317447c4506ba1ae42bc000906b0f89441615787f6a1e743cc37947ad8782103c84386870efb1df43d684969e9307fc7a4510386ca13ac28281cd0a613d261578f489ec33d843e651019c423c44828500d841e1fea298c5312019074614b81d0a1ff3e4c7218fc48f631c8c3d84f3b86ce3cea3ecc5590fb207da87ec88f030e22a287dc5d10cf5281650289d5030e28a2075c0eb083d43e655c81ed15553d260bd8f488e431164157817b0ab207fc39087f6831f091c0c7446b88d60cfa3e9c7d10fa61b5c3bd834300021fd2089cef5022538062758e0082c70f6c0b150f7a1ee30fc1b68c38a1ef0d8c1b08c4aa1eb080c36d50f38ede0d1a395c70b0e55378e3438c16940728cc4eb8525146919d66fb83611bc5198e33186749363280c4d850f1823e0522877c6010802175427d4117813e07e415786f70dde029c39e8e270013044c08b8009070a07ea678c3fd07f233c2876c6531dbd114625e8450a1d70ffc1fe8deea1d3013c78250219e3a1dc4720870b07fe1c6c05e90970296408406250e78ef61cea872cf111e453a0e02d83751d05070e7d481c30505438e02d83751d250e0e1c083830233046400481faa1c3103c576c4bb0d0e2bb224dc3c908b2053424d50df9e5618a42fa81a8a1bb08f412081a2a05b0dd4816509da13a41325d3c557174d436e0e6818ca1b308247ad50d78aa63dc286ad0c720d11f3e32887ce9ff30a5c7fc4dd98d0e2b726e8c2790a31357e27784e91abd1fee1d58f930ff624225e0c455078e3e3a5decbbd06da0d8c6e84bbd9bda0d846ec4bbba1aa2ef41b6836317752ef686a8bc106c22ef286ac37106de0d946e94b95972e0d845ca5007a00e3df2867c3c5219d434e27e854e9eaf180c7ab4387870e434672084769e2f022c22c8f171e6d433e32785530756022c25c845512d23e3c3e2833d21893bfe77f8f1ca19b110431050cba0f60d0a864c64f0ad1431e27784e91a8543162a98568a0b300dc1d59058a187154c4cd4c8b8412084464550c189de41ec71f499b8ca2266a85fc4e9213142f6325899aa177103c783437786ee40b285cc0370756270475d4ecf9c523b3a7dfcf111edd07e615781f91f7d41de05e9076a16f00dc24283f51da93d461d984c51ea142d61048d66a167414c7df50b1855e07e273cc4c71cf13cf602a90491e7935666fb84eb1ab142be2a98e449fd30eac01b84e91fd13f261ff84551f9142b6327899aa157015471546e78dce0922854c1c50a2d1226244858ca14f08246b24f0388ae3c0a852c06107ae0d64851cf25038a38b2829c3c520a5427e7db8457213d3c8e01d8f22a143131c22d8690a13f420c3b550938aa6424a84ecf4f095d1e9684b87a51f8d426e78e87a3212d42662ab86daa12338fc277820d2121425e22b847187fe11c284acdab1b2214146d75093a0a61daa848c65520f5423e77b8e2901093dee0488f7a8823038420846b98d7208ca846c393071223647c28484a093010c0849048a11706e40f35089861e0cd272ec3a9068639742b85087809a23aa842c55312d1420e2a983c10ea542062a983c10f053ede1d38fb69fb33f643b8507f8c8a0ae27acc0911eb11f3e2a9856e8f7f1e9c3df87ce9e031cf4780507d8802036a83dc773096215aa83cc5d509e941de22c8902a0eb0b341464fd59faa044a755ceab0c3941ce11e8241035141c62ab85531ae141be0cb829d05da094a3cbc03b07fa1e5a78fc03d1e3d41b60ef81db050541ae3bb87f49e03155c1018f00a0d3154c36d506788ae1c7a832c313045d416e1eb905aa09b0f6c0b0904d023d414e04790529c5b1f847168f24a0c7025402a80431609418602a806106f5417e11e8241035541761d5803708ea390c04f416380ba058a23ac45708e9416e30a861700c20d7282cc3fd1dab3b5404f471b9e3a1c6c7e350579e3a1fec7c950558c2a0d720fbc17b03ed414e22c87529eb311542ac8f58a0a30134798504f87b605840574af18d0e103c578504d803202ba824c1df00f940fe02a8e9288a3186c228501987b6057405950178d0e2b0a80ac60304a93c664bd8f18a023185c07982828ddb0f143764fe986c60d0a4c2c3c1130920d635088349fcb084480a4f97851e3fa2781c03b1e053a8e1d68ea289671f8425943a18d5a0e827a1c4591e853c3e2ef8f969e0b00f47874cb5870a3c1248fc3a719690a36146891e9fb7115c80c4fd1899640fa7e0c3c31fa13ede0188fb694270af450947b981ee1ee2501c21114052af62f18abc9e4300f47904909807624223eac2390fa93a861dd8ea092c70a344b1485f85fe217a38bc3050e2d3eb61e58fc09f4b14848084f998bca405a7bec3a91ef93e561468fa482b70f740ad4f93875e257a3e7c5210f9d0276171809c92b30b944ac46c38d8639524dec29f13793e162ff8f989f0303ac76c48d58c2e2352748c5f51d213d262ac81fa8453) (ReplayFast.packedGroup 6 0x29ae16882c914d52b2e7428e7c94db0b0416782cb14d9284e4d88c228f4b0e9c3d24971942625c2543c6a7150d2b061d58bf8955b0d8c8354aa7875e43fa552c3a7212d1f7e1d3909a87430be41d047b98f723f7a2adc55b0fbd18961d38f028be317c43124aa18766402a484c15f21410d6e1d3890881df03bc7a941f1812207c2031c06306b52a7e0488e50950b18fc1d14a7586d2421a538d025007e14ec8164a33877e3f4a22ec3370b2e166c1d1835d08ba106a4f4c7790dae3eda4f1c3671e81271e25d84590f59270e25b902882b70f74058815b1e3125c64e58d88910b07841bb47ff8aa61ffa408c5d520011fae3b587771e611f1e2cd8e468f0715ec7ae446b89d2154c1d487c70dae1e0c23590c48ea3193c32a8d8c8b9f00ec8104443847a0a744bd44379cd601544b843e387c600421c7d02b0fd60c3a18cc1b91e3208b2187c5050aa60f042c742f788ae12dc0a68f0c80e71dac3bb8fce80233eac1da83b3076e0e9440881070b9e00440398da3216a309a039cd9d00e643dc6d190f31b4213a45fc41cf994a0d8c6594073984e415c66940118022204403983b3020e100c08283e11f560e341c481cf06320c6c39f84af083e3134215887b0b5608c20e7c811020e00441c7838b221606e471483e10766100c308861708560ff459140119f56173c72c8443008605fc1d98811020e100c08283e1076a0edc1c680670022020402a82310b5640f421b875105ee0c3c18c88850d220af420f81ce910b0c6418990f08ea3016402a822c8c5322140d344379b42368c6138d670ea2334a0e7c42b13d22a1414783210ec61cc40e781b3086e2b04556842d156510de21b8425087a2baa2e7c44307c242ac2d482308887204408483e11f560ed41c683891466270c22185b10b52278c31485cf1c2e434a2e7c5d50b9e271a4f1c5c30b7e271e7f789e70951110e4e18a331022041408383e11f560ed41d983b7071a0e2472c8443138e27cc26e86bb0b863fbc25449c789f239642018c4e888713e42018c4d13c63ba42e184dd0886431c4e389db1b75110e5708aa308862b524f3c59f06361a524f1c38d071212a421586bb13e527661b08c24938f0db433a49c393ce204408383b3189a270c7d589e71022041420f83b3020e100c1f0842b13e616ac4e349c586c20db44e28ddc939f0a2488f49c795be08c24e1c9e7102204147d5841f0766041c20183e10b52313421589c31f7208c2215d12308562a7c2218ace885710ac2168aa48023004400c8080938716c42d48faf10223954795853d0a6e0f8451989e7020a3eac20f83b3020e100c56f8c4d138e270c4e78ad715aa2b744f28a7715962a841a58187092a353a4e7c9e30856123c4ec8aa314e22aa44e78aa693c72b344f18ad314ea2b4424989cf830e1a846ae49c39386274421589ce938f0c644e34c4d87fa0fe466a4adf82ce39aa50ec3f9097a28724f3ca331022041c7d583b507660edc1d28c4d0766100c1f083b5076e16c472c84f91ab2367456f8beb18960ffc4f34adf89f2100c67390f313cf2a8c4f3852715bd313e62784f91cb235646a690f71bb1353672c84f91ab2376467383631baa33848068d4c99cf350c673900d1bed37664ed91271545313e6f68bbd13b531366268d9d1a7a368c10784ef0ff6334a626cc49189e311c5f58c4d1816115488d864f07fe401a519c8110212041408383e11f560ecc1c6838900e606e484585b10a9216a4519823506320c6c257841f2252100c6d390f31b3a367c6d284b91bb144a620191291b5233546d883fd0976448a894c3f9224612f425b8db8a2472b2c550843115b128ce1c489ad8e7e08ba408c3e11f5602140dc91251022078c2a485a9046a38c47358157083e26b45a28b43050520461f0808510223a4c02a8a3290230f847d591251022448c138841f1c6244a2895c3fd07f22fb2894ca330109448e30b80852116010c03f8057035a1764774481187c2021489281b9102208b25f2c4e90ff528ce0dc9125045920461f08085225216ac43d89ad1f5639641da83b3076e3ee47358055029601fc021908b09f208741518be51022356451948119022359a519ca25224628cc0748a169ab3431c6ac5129a24a0f847718084a24f0ffc6735125861e0c640bc4a938baa2caa546c31920212a1e34f86a515252a165468a85150d43ce6ce83ff19a5419615190889f573eac812859b04613eae81281c50c2a0dd41c4805b06ae38c4735873f02ae106c2ea85d91c52021477b8faa97f300dc5fc49afa24a26ba5fcd0f3013d2f961d29065224a449c5fc8be51e063032893c03d185230945f38bfd06c64082892c4e909d6304a891ca33142e148c51a5065874a31846298c0317e2431c7814ff1874e0d8425b909a9e5b3fc403083d106b21f8470880f31e5a3eaa7e9c40f096e3aec7e98f069ce7119404b83371ce5413e8278161209a017c83280b2a0170f34805462b8bee18aa750c03f1d4144863f08fd709423fc220ec4c508b6058c04a901f0b3e165c254841d07b111d61d784749e1b0f1c2078f0d1f9d41d63569074a23f092439781d48c4b0a2c061824c8a2714dc312862d0b8209bc28947bf8c1a13543df511d841608046b1511b897212ec623473f9c9e0c6405743f187e203bc05f47238bee18a208cc7230e7e046288cc05504ee)))) (q (q (ReplayFast.packedGroup 6 0x3ff40a58d811b0a116474a8ce68c73133c1da85af1b1a3f5c1af81271a0a169c6c583491b0218e44e38d848ad72ea41b28135199e15ac6b987790dae35222b5c135199e2ea46c48d5d1b0a13242b58d870b6236346c0813d07fa360c33f84030ea23b7a2b5c365026a333c6c48d490ed61ddc3b984b1075241442748d8b0b5604f46c187510ad632d42b44d5d97520d9409a8ccf1a9235743b54d499e3a35226b9c5a70b5a362c8288d869abf16b46c4470989d61c226aec77714ea36026a7c5a71b1535361d5834293c736146bf8d81081e32842d68e6b203e361c7af8e5913c534566c28d15049e360a68ac4550756022c02d837521c6333c1ff84ed1a7238ac0218d870ab613a468a8c910ff61dac1e38cb50ea532861ba8ca09a2b13a47f4835b1afe438c6674ca19b0a35fc1bc8d150ef232846464d159b0a36043cf86d71a2a308c48f8d49827a360a68acd811afe0d7c1d58ebb1e46360c673c139199d32866c283791b0e36046738c2319421de436b8fe90b4e3622673c13d026a048c6c18ccf1fe2341266fc3a70b9d328665085a712e132866c0835f11d6358c00083791b0e169c85f8d88991b36046bf8d871e76362a627c197151926e60db80268eb70ac43ad83228b8340f4812902d137217042d58e1497f318fc3494bb987f212f47de4b63881e12ec22544ed89de13b25b0c3a71eb12d7e01b8f3896bb00dc1d88f61215d2b8604a83dd1c792b763f080af00ba107a56bc48105d619fa569cd3f14ab36ac0e68bae91ab3f047888e3e8fb708941c747b1866e0dea250c4a11ebd1c2601790da8dcf0f447728e108cbf0cdc1e583a286a72354013835301ea107a2c4c52d09b7061c6a143bd84f209b40f240198032337c09a83bc8957197c2bb867119190ef625583bd1b6112ae6d385891b36006466f84ab1942136c379876f1f6e438c5dc44ab8b12366c2558ffd1b7116262c48ca1069212ac31c8db88b1330cc26d86f30ede3aec6d344db986611a400c8cdf016e2ee426d8dc3076a2b8226dcc33075600dc56b809e895712ac26d83ab1865136e26d84ab9b4e0ef46d884b70956366c22a801919be438c5dc8135186600ac1fc836f1f7913961e583731db912ae00c8cdf095604d461944db8032337c0a183a71b6112ae6d383bd17f236c2248cf11201d0ef600c813919bd0d4620781ad9f8e1ec47834073817a031200cc0731772369c1b780f907fa00646d881271a2a045409e8c32822b02f401d8e75201d01ce00c8db1007612441d981ad1b3604546dc845b098a0f34718813d1dba3284619835f06f2013c1e183ab1b4e36fc79183fd09b61dac3b880730eee1c2c20687f51f9a12a46e28d150b2a169c05e833b1b8639947b284e912e506b600c824f1b6104560d687771c4e00646d88d9b077e369c207836106ee0d3c65080071cd6052c08a835086ef0d847e04351824e34520d6c6ef003236c401d81ad18660eac04f84e5027e36320d6c019027a36c200cc03b074e0ffc00c8db906ee06b46198351024604ec68a8d8d017a0ef438e8e270e121e740658fc9048e370c72f8d48877b02f47e386f1029639ac6504351803236e41bb81ad18660edc5dc8455074e12ac78e876b0ee239041a88aa5024634521a8c7770df612d47eb83e719420ef41e783cb011a3f8c3a98dc51b360d3c1a88589091e02aa00cc6e7076e24ec3ed801914aa1dac78e835f15a1295600c8a5515a30edc49d4a558eee38c4650801906be3c743b8870b00760dd40918a54958302f47b287de80330ffc01d8c33035a38c41af8ca11e3a1dac3b887770e1600641ba8a559a2a366c6d3882b817a1f7c02783c31ec91f6e5dc87db06be3c743b8870b07fe00ec0918d15017a3e1c6d347db86ee1b9c6dc437786be3c743b88e4107fe0e9c77e8da6835b02641bb81ad12751b9e61983ff08d20eac01d80c10c9a328405b8bb9035a13241e68019127634541af807320421f7c38d8da70806103421688410296029c5688a548c9b3ff431cc3db02ba058c80c84c915a63ba4568437786ee369a276c20f15810dde6dc845518660ffc1d5803b096e3ef41b6836f1b7e2ee41ff84691b7203042768d4903c2010c042837701d6366c6d384031fd513b66198da7154e083c2d68dc289b7121409e813f186613b482c836f09b62ee2276c4e51b19136e248836d06c236fc6cd85a9066e0f2c8128639074616b426d855e89cb08146b941ad876a0ffc0d68d1500322b745dc905709570dbc6d341ad876a370c2648b6116ba2b5c05e845707fe00cc1c68389075e3e4c560882b0fb61bbc37986f509da13bc272814b0e12390425580c5019611dc20682c7051619341f586e6803338c465084c9079a2d7c5b1815508ca12bc255840d00e624ec1da8dc315ba2b0427484ef1b7e35247158edb003206b418b811e80e70d7c1ba900f00e6366a570cda71b620fe409a8c33075600dc04590e31b360d8475d876b0ee21dd43bb8e410df22b841bc8dbf17f236e40908e311a2a328422b83c3205611dc3a9809f1b8a15942d38dc297f33aec575c7711c82247a570d0e31b3624ec81f8db91f82328256ecdc315af08246b94ad38ba211844f384ae95a312ac256846313cd2b3e295818720e92a3614e89548a27357c706432b83722a32193c6cd0a250976195825d064d2b361438ec71f3d) (q (ReplayFast.packedGroup 6 0x5043aa85a909ee2cd45a78b310086175c2e284f5109e3be42748088909f155c5848b3f06c6213a27bc5a904d617142d586270b4e05042eb817f09ee0ea410e817f218e2cd42ab826b04ee05fc0f3856d146a275c3e4876f169e14bc78f41418b4e05020a3c523130d05062d585a90bae171400c8b4f16a613d42748a79021a05040a38b21166a2d1c2ab8ea294f3174c2e2827504d608fc11e82bd0ca20cd433d8a9714f20afc5414aaf87ca2aba50ec04520e51d5658085a9169e2cd42d3875516a5285e2b787c5131a1d4c5a5845722222ca250ac4a7063a03cc34b85d10841284e18380df0e9d27e61bc84f893ef0a5c21e852f0c4127d62978ebe93c730cc3278c2e93b735a41018d3e93b3431c6a249c9841235a24e3c9d9184d26e60dd81e6930b05343d247f5878e3c5a3cbcb73185a0734604477f80be02ba3adc1351851130e3f787b70985168e1c885a28dd70abc6b4463990361c5a2e7ccf718590e3621c86ab1be50e261c4838d095d07e610281f88b8305f40d3456b82ee0f9a24ac1b103a20a5c2f18ff68207125408145658af613d2259c9db0966147c296852913f112ce25985230a4e27da259c9f50a5e2be2245c0b71761117602f8f82837706ec4dc41ad85f61d6a0a9c361123e3ccc475402d805a0fec7c3410d821a2ea40a981ad1b010d262b2898c835b0d246c183a7035a361422a810d175200c41fc84b71f790d261a4813d18450d260868ba909160ecc26783ab035a36140868ba9012a049c1e88fd71a0a0d2403087e11e4a0dcc0ab8d8708ba362c25989c71b1112ce1e290931c410d260d68d85024e341422c84cf07663f5c0868ba91afe18e46c48d7f0756022c0d68d85021a2ea46c0837b14ea16a46a78778835b0d240868ba9026a308c05b8c91035a12cc6c141ad9b020d240908d05026a308c22b8ffd1afe0eac0d6810d175200c47db8bb90ed636343bb85ab1b1641442d88d8686930d24667455b9e523f32245c0b719210d266c0810d069235fc2b58c23175206b426483cd01f20ff408a80b71a0a32440a8846521390d260d6810d175200b47fe8c910096360407c83fd069236242d68d87091634e472f89e289170734244c4eb00e21bac1a243499ffa36041fe810d175203e4648804b035a00b47b78775010e02dc0388c2315a20dcc6c384e9039a34e473081fd2132358a0d6c10d1752054e1b78d80821b156c0a98d81099204341af836106da2a8449d8d7f1b0e360c1da805b21c616c471584031b1a08845098a1c821b04346738153079a043476e83791b0e093c6bf855b184600dc1d58d811c623244791876b0eea1ddc37c902b1b16169c6c488391ac504362ad8c2302a600dc1d584c9079a36047188c911b060fe41a0876b0ee21dd43b787771c821be40d68ccf20ae04346828fcd081a3f3c6bf83751aba25c2086c10d029106b66c0815307f2156c6118037075638c4648808b0242438c6828d7f08ae0f0c6a4878508ee027c2b28d8882a7054c0d68c9119422b7c04241ad9b0206b46c681531b0a12ec1a48ccf1942021407b848906c20db46bf8a171b0d12262ad8c2307563c8c3b587771f8235fc02d83cb1eea1e5a1a4c153020e328404241ad835a28546bf41ad9b0a0efc1a481530ab6308c0458ca10b62134c0428d870b5e16ac0758d891b16360464683b10a0a154c20783670ef21dfc55590810f5e12220a9cd850ab6308c59e8b3b0b9e010c0f081df03b6361c650848b029603c44bd906d1922054c6828459035a28542d785ab1afe36246c583b1130a36020d6c3c71b1a1fd46bf824f00b6438c1e58d83199e0d5c25c840d0359122e65085cf03c2361c0218e6b1922122c6c687f51afe093c02d90e3079617046c1807f199e0d5c6c083fb1cda3fea3facd8d1b0e1fd46c489c91b160f3c76e8d830cfe193c6c0903d06ce186c56249c98fea161c2d9448b9cd6324465085cf03c2361c0ed8d850ab6308c26985af0b5636246c583b1142a35fc28b8d810a0a0d9c4c28ab30916272250ac5af1b12156c68a8c228b9f173c59e8b3b19423a4c6678a1503c6077450b8d5f1fda32426afcd7f0ab6308c1d58d391b0a1fd46c48a1309de3d0c3fd8d05024e360a50bc55b184634546af4a159b0e32842e78e93199e34e42758a1519223ee473583d11a0a052c76e86251b05285669c8d8709d632842ad8c23142a35fc1278d83223a1fea50acd391b0e13ac2ad87f506c6088450984f9142d173e02a8c9100b635fc03a80571b0a156c6c0841f081e1fd41108a1306c228521a8c3c3029a12dc1a8455b827a360c01f85cf192238c40918d851a0a360425b8135199e1f7c7f8835f0ab5173e6c085cf06da0d846c38a711afd173e0918d05026a333c05e803b027a360c1ff83a71e3a173c3ef876b0ee205d43bb870b1f5a03146bf842f1f9d35761e683b52061353e8408d8a8feb1fd46a7455b8ab635fa23ac4bd0c9e11d23ccc64f0f3135262d38d8b0fea324481f8e311941278e05b8c228feb16b40278d870fea308c72f901d1a7207f46b18f3121ce39223facd87009e0d8c3fa87790dae403c7f48d8913c6360c1fc8d808967131422d815d203240dc2598fa11ea1278e4f18c91075616b46c08d8720561de436b8f2319cd278e1a48e3113c5271e1da84cf016e32440938fd71a0a0d7c31c8d7f0fc2) (ReplayFast.packedGroup 6 0x1db604783a9213d18e631c87b28eab115c686475183fa4074565473b9a8a13ac6dd40f184fe03c402181e687270e4c7ff473989d20db486540119fae004480f472986c23c8a38fc40f09761a1c87c449187fa124228bc61b16c5071e28b8e59038e38421aac6170c2a0d52227c61b0976113a33bc6770cde16ca384caf515ee1ab454a42038aae080c2b646598cb2199455d46618cc219cc55d46ed8ee239043b984b10caa11dc1c285688dcf11543278f468cfb17fc12b4627817a115c1ff8f1d0ed61dc4713870b1c823f2a0c6c4eb0319129625290028bb306d42c587688baf17847f945d381a240ba2e2c2fb100d00b605e802c8a1f1d4457141e583720792230c3cd08c20e8a1acc36d1e450196032850f06b1163e1d486551f6e0fe47ec454d80862212298c6552181140601b84571f79136e8908f2c8207178c21381030f22187a24ec2a70c4d11f62f582cd049111ee2fb8e8e88cf17c474b8260871f0bc433e437f808201fa1b5c43305eb038408042b380de03ea087c5f9021d09de08d82b284eb1784224862081eb03d44df426b8a9a02a2121c5ef030e3fd40ea424185be3dfa11fc38506fe12dc1fc846e80af08fc02c8057211d08fe03f808103ba38a2015c4bb0055084e23e840083ef02442ac83c10f1905062a983c90f1904761d590e8815b3c441bb402b86d21eb2009c0ad16a6004c5a7802b03fa04745988b350412081c584810d008a084c2a090dc823b0504056c0130b5a2d3a009c02b03fa07dc08e910f2072146c13b827504d6090411f823d021a169c117824303d62c040d18013001a15ec17a8169015a02dc58d42438a3607dc2d385cd023a00ac0fe910f075600dc021902521ba417c59f876d039613841b187c283ef04740158b5304122cd208ec51b03ee090c01581fd04ee09ac5848b31023a40740f5424383ee2c2472f8b3083ef07dc0158b3b03fe2cd20fbc13b161105065a9802b04062cd208ec5d70b8a08f427a801280eb148426d402f806e435a015c075028209dc13a824300ea0504280802b161209dc58081f7005e16b472f8b4f1c5a2cc488b836a805f050403a850100562c240fb8b0116a60474598802f0a621b6a08ecb53076e2d641e880950bae174c13b8275206a08bc2af8b351c5a2cec05986e7167e114c08e83c116520ea438f41f7876e0f4404a85d70ba609dc13a85d90b1e2d4c0fb83e7045e157c05986e7093a11ec08e846683ef07dc270854b071d163e2d68e5f22262d3a280cb590ab22cd2015c075028209dc13a802b048708bc80f402b848605045ac8b01005614042d68b5320d214c61b78b428a032c04121814100ea14045a7436b96b22cfc3b6836b0a6114060158b5904ee0dc41d583430ed61ddc8288e2d167d090e03a814104ee09d413584e104862d4c2d68b4f0a0207ac2758b3120e600341178e108a034464889424383ee138403a814104861d541e8827704ea41cc006822f1c9d090e2d880190762022c0a08b5900ea0f444eb854b07ae2cfc1e08edd168e193c50b41f789d22d3a03ac07516361c241218b0103ee140405b8b088a0313845a9838f943a1d520fbc70916a605045ac8553048607dc2d8838e83ef1c245a9814116b2154c0fb87c5075215b20fbc709028216cc00c824316022c6c59a883516a62d642a980b716120edc03a87370f1207dc3768b311696287429f893a871f2c045a98ec9169d090e0a0883502822d643848b530aa62c6c1e4807504ea174c1c78b4f0b621a541218b3f204a140429a858f109e1f443948b30848700645a985530752090c3e2856d09c213bc4278b308487154c046823f04861bec3c490831fce1bb4229814b1696047c81b8b2908ae2d1a394c73903ee2cd21c7cb5916a6146c2e69025167e3f841c74709963605045ac83c900ea16b42e68b4f106a2cd43848b311cbe2c2405b8b010086213c2be90dc8e132d643ec81f70eda1cec81287290e122c02205c1b3223d08d639a87f1114d01d653c8b4f0282275c135827714f207ac81281e7008609d411a840b00ea20d4468876d96b2141459f440b881609dc53c814104ea08d43b6883596b2445458d476d84d609dc0f3814113ae17143b685b3106a234c4fd8a4d1496066c52448d391a627f429189ff0336297a4fec9fd03362972469c51f0a52299241ac2bd02fe08fc11e86cf0d821aec36682f5033628e4469851f147a290c5348a6714b60a1c2f7883491a729045308a5914c6234c51d4a39947228fc5288a4f148e234e143910c8edb16bc3b68a82881705044eb826b04ee29e40f590250816234c5a74a8395062a5c4fd8a4d0afa292628e8a48952f147c29189ff0afa297a541ca4b13fa29942be852914b9234e13b8275046a2d6458d8b3f166a0d8c73f440b84d609d454185af066a29e42e2876d0ba6050434a827703ce275c0f59025008608d41f2807516b2006458d8b4f167e2cd42058505044a234a468c8d111a7234c5824a83828229e4135827703d6275c8128b4f16b22d4c5568b3e94f3050453c8b5884270114109905e94f305042a585ad14f2078458d8b0116a60f2405b83a916120edc81a813502462b4459a8b3b16422ca483b8b4a94f32d645988b1b16a60ea427785530ada1f1439b8e491669275e29d85cc909f010c839475589de2cc227bc17f043505062d38b530b4e))) (q (q (ReplayFast.packedGroup 6 0x6dc5398a8915721ac436982ed1b1903560678ac7036e29cc03b87f11d3a2a2455c86b104ba0b3c7c28ac8819f033c4f08ab9151226cc5638447036e29cc03b87f11d3a1fbc37286b105260ca41328e98819f2ae454489b3158e06dc53980770fe23a743f786e50d620a7406781971432097414982bd059e0aa456489cd0bfe037c07f8256819f06dc539829d15722a244d98ac7088e01dc3f88e9d0fde1b943588293019e0af4129825512aa181456486d3155211b409c838c819f0c9470f82fb0202294403381e480ef2a2455c86b10526251c4a28abd155201dc4d984470c3e188c2f0851b157e03544f086e3053a067406780d913710356149861f0bc22afc2ef8ac90c46146c2dc85b50c0a08f43048525158618543e384d914a21e0c17d8f97033e0ca40708a190ebe2ac43ac83ed056211f42ed407795120a4c55c86b1157a2aa44a38945053e26f446c80d500ee2784466810b157e28640ca81a101ca03c44668abf057a0a4c30f86230b6a177c2928ac915860b643e38a7f035a29420dbcac715122ae4358829304b606dc55e8aa8836f2b1c55c8a890d62096c0db81d100ee27820e8cac71ee6146c2f28245052607442928abf1586180426c87c714a2098c3b18747049205fc27d425b95122ae43f88e9d158e06dc358825c836f1ac414982cb059a0afc50c8ac914fe0b7452881b70fe23a7431d424b890627ba0dbc929157a24544d98aa9085a034c24185fd0645042e55e88cd15522afc0cf89bc81e310b40858ab10102016c7c04077951201dc50c80f1158e06dc55c824b04b629ca125c6b105261794165825d0ec61d1c4cf8e1304962af430f8abf01822aa421686010d062ac212dc0f1158e2a240db8ab90d6201dc50c825b1f0a034456486d30dc60b3c55f8d8d0ace0b5c1d08a7e84b703c45638a89036e2ae4358829300ee28644d98179088e096c154825d1b1a1d8c178899f104e2b22154c2cf05522b220dbc0f1158e01dc50c8a89036e2afc0b9816b1366273420282bd05960b041678a7314fe2b2414e85ff04ae0484765440581be0bf414983210ec61d1c3898e1314e60a7407f84051e1e2b24178867c880b1104554860508fe101207fc0c101ae03fc2208aa8836f2a240788ac7052601dc50c81b70e921d8c3a3875d0fa229cc2f2824b018215040b9816b136627347698aa90c0211fc40884051e1e1e0c56447d181e22b1c5448077143206dc3a487630e8e1d7414e9015026e1b8a3aec17f033a258c539474984ba1a743568ac90bf6133c149825d06421ab417c8ac914fe15ec74541b7859e06dc56440f181e21b3443d447d8c7a29fa154c2c114fe09de08d8315048106de15e82cb14e60674546407780262a2413b8ab908fa2b1c14986b100321b4c1778a73036e1d8c3a3899f0eba245455e842d15522ac42fe83ed125226cc03b817f1f32030420341b78c761d243e8407785521ac41498947128a422c0f381e914a209fc1408279036e01dc31d910900c61d8c077899f15621346216891488fb09dc078cab900262a2430882ab1c6e152456486af00321f644278a730bd60b34086825d0ec61d1c23e824b02fe03040f381e904fe09e4078807709ba38cc03185c3155204fc8798fef08462ac213bca8904ee0a1c1498a73106a2b1a13bca8909a229cc14e819705de2b2441a8ac7114e2aa444286ad10b61fc474e8749065229fc17e82771399229e30282ed04a920d63668eb889a313442f585e5159238dc56344d195121d8456482cd106a1a7436684d104ba2b1c3b18747133e092c06088a708062aa2453c85b110b05cc4d9483580321ab443d8ac68ec31b1c2c082f3090219fa177c2ef189d1d7628d85490a822b1c55f85e10c391d2617c8325057a0afc1618a73189e2b2213bc2db04ed096e55c8ac715121ac422382990da6096c53989290fe23a743a4825c8c770bec194425b8d620bc42ff875d14fe0be431d8a5106521d8c3af899f0eb22af430f8aa90b6a178406b82b1157e096c0cf8a188c770bc43ae8a7f05f220d44f083290ec6267c4668623157e14943e38ac281e32ae434e89b300ce0a2c0788ac7088e24a43f787f10dca3a7431d8101139a05a45448e1f0e930af43b040f18e92449404281b90c220aac36781790026152407882828e932ae434e89b3010a29443a4816915120a4417d83290ec61d1c4cf888514e624a45638e3715122b247d185491c662aa2442ca89106a1b4c427c549015120d61788c4f0eba043450c82c114fd1d2655c869d1366019c4e681790e92037c539809d0d9e2aa4563885b08720a64759476182d22a2415f82cd14fe1d74564474995721a744d9828b00ce27340bc80df0d9e2b1c2238eb31229101621a8323880a0fb4558426385f60c8a0e8ca73158e074441a810c83a30af4563852b14e6061c14b85e104921d2439987450ec2098c0e84835959e2b240c3852b052e0afc1658a7f14320b7452886330e6a1fc4466869d0d622ae4240897e84c706c4528825f04c62b3c1908ac9057e0b2c53f82dd1431201e12f826306523adc46647d9850e02a453947d194fe0b7452841d58366149c0ea47958c1e09a43ca84148f8b2a147ce440b830e01bc20545a5851616923e1c5ef030e447a3d9c60d036a284a3d6c0df20251e4622386208f1b0a6c17083348f130bec0d8828f1e95) (ReplayFast.packedGroup 6 0x161c16d8871126a24f449b88f90b3217a41f4823b0f7e24fa16dc5990d8a0cf4467887d130620a44b289050c1a149c16d46c5918a21cc4a9881d0dc6252447d860d05b701bc07082da8a7b3a4440f8509131216fc4254509928e263c19e895c89e300643578337104e232c50a896110f60064413887903060a3c0d8851b0a6e14f42a3897512e624e44eb834b08f6142441287c10e6a1d9a072c31700321abc07288271196214443d887909e2060e0c1897308ff11fc36244f18032209c19d83390a3614dc2a38975127218344eb847b0bee209474480df00de240416dc23b0f11060e2708879004a00543ee8515035223a403a897481cb0c5c43d831706d60b6c0fe86c5059e0f940c1851b0a6e13c4467887d051e039479588ec89e3179c2b384f1067a1b72278c871118213c449f46dd918a21cc4a984f1851e06c40c284d509e1060e16d81fd062e1b141f28015003a0cdc4f987dd132e020c0c18bbb059e251c43888c111c6145414780e50a4224fa0c1c95110aa24f4414887d11da037c21f818308cd1b16748853d0d8911fe2be888486d70ce423f88a685f7215419e884885b70c5c1f2801d072202d400a817300fe0bec16d880d106e22640358321814e2e0217dc3e506760ce446e88c1101e20ec46c806b05220bf4463836b0dca1d9419082cd058622e445e85f91d110b6e18b83e5002a00740b9807f072202d419b82fb05b62184423880511b201ac43d8291109a0dac419860f01c210cc38781b10e9e3a341b18b0685b70c5c1f28015003a05cc03f80a705b620c44a3806b17010b6e05382fb07ca005400e817300fe0cdc46c82db0f0608ec16186dd104224dc14880df00d60c845c1876306c21c4c08046dd87ca0cdc30780e30dba20645dd851b0a92202403687888dbb038c30782fb05220c843b1875f0e261b743d981b113be01ac1b549df86760cdc49f8ec310e11e0e47c881311fa10cc0358b8485b70b6c7a7431780321ab43c1890b10220c5c3218f4f024a0aea3c1c019063e277c3c1801902e61f1a4efc23b063e006435687c7102227bc4f0885905fa0a4406f89df0dba27ec2cc859f0c6606d40d049fb835e006419d83370a3218cc0da81b3034219ec18d8ee293df006419d83370c1a183c319896b0b32146424f82790d31277e00c86ad13c2216414882c305fa277a4f0c01902d61f1a4efc7630641262618e898893af253429e833d12e52736413892f12561a8448e49bf8bee101a4dec3e50c4d25164a28ef09023204435686a7134126e630986371367004c55d49638bfa0ce4200495586763ad2442c33b1109120600c848105e217fc7578945928a26043538978928b1ac4354899c9253009400a853d0a9218a246cc339066e1d62469c31b0b3e3b8a468c33b03060614478898b0c07180c27e48ab803a0e440578e4f0b3e35f2453c5f7080122162fa853d09e9220626488c88b87009400a85fb0b85128e25188c88a2b0cec19b8514909f006409e81750cfe097a2c4c8871286262c2c488f084bf097c42789810d3e25f2427c6a50d56268212fc999133a1a844bc41d986760cdc2cd8e1683a7076412f81d2906b43f40c1818511d9209e41389a10d5225f2413c6af0d4626023e3c7c713321ac44be4817884e2582109c5fd042520464ce86a313311fce00c892b124e1a7c355892f1afa24723f6c58101411f1e35686af12f11e0e41686ad102914562cc8510837b004c00c81bd0d4e1a943e385150f051f661518025002a06dc0d5908a8a2b0cec19b86150a2a19843e8c26f1cb506f619d8337132a06f444447c786760cdc49181bd10d91e0e1f289748ebb0cec19b8983037a21f23acc49f08311d26309863715751cbe493851d12411ace832891b0b45147e4c5851f1285051e359814712791ace28f86b28dc724d428f89508343068445f467b8cf6221a362c33b004a00547d885f509f51ace28e89408c6718cc4c94683915e22ac29288648cf721b435688828c67264435689228c4f244c4a086ad128518161cc802302ce43c22f7c8e90d5223ca004c2af0011174e17989428b8717fc0d4447da18e11f22dcc5b905820b0c45945b9912e0b2449545b58b06225c16288e08b070b0415f888e8a5b2054160880c8a27144c44982d1121d144e16282c7116513661c5801505ce028223ec51309d63582202c17b0ab22a7a1d0c48708410e3679580da86470e2c1c887b107cd0bb609a813d08050b664a682b312ad0b5e1d3803b0c4d0ace19c8337088e10b440e8fef12910ac61d590b68553037c07d429f9ed2113214ec5c321f5099e06b848484cb106c7398ee884c70e9c22a84b9201109861d3900884bb0e9c7e1835a84b71b1424e424d816e325a122c291102e0ca2121c0a91c66036a119c5810d8219fa0f2c3c10fe5074631b85f30d6619ea0dbc2e50d920a6c84441ad8c7a1a020d0c8db0d5a235a0cdc6b50465065e75581d8832b277c3c2410b851617bc0c3852d049a090c3a582670dca0aca07fc5e3219903c614a85e10a561e42072c5eb03060924397863281b310a4070826081ab066c27c40d18b8641e2067c5831df501de5638a89052606dc53980770fda1ccc067829f01aa286406c82bd1eee2afc7c28ac9058629fc068888120de174c2df89e102fe14ac3198f5514a103660db8a73019e3e1406a8a19158e)) (q (ReplayFast.packedGroup 6 0x1ae325806a83b30f4420e41af875a27020d2c3a71dfd068601990b283070e9c7de4177806642b20b6c3ad1f9103a610890c281b301a40368818816b20d443e886903122192037c7dd08fe151c0c180b5124101ae03a80e900d611fc490806f0fba060c2a380b5816a245a037c07500d603a406c891d021623840b6806e821711fc49082ad08f6245c19e89130a8e18b2037c8e1002a008c40a806f122e036c236843b01863392037c47f12420ce42fb82570812212c48980c110da01bc085416d80ea03a403580d908fe24842f38083125e096449183990716121409f812708f617dc12b8e1b102a212c48988f7051621b429382c708150366041807501d224bc03588d91232133c0b9836b002a008c1c6836b122e05cc40a84290bd2006479588e105160364061871119ca1d143298ed281d305d4035838b072221041f3406b803203a4355808300ea05dc497891d1102006407486ab00ea05dc48e8083125e182419b88f7047606943f98a1502da167c2cc8919102a068431980e1086a0a6418081b504d21b9408081af00d6189a0d2c07502ee23dc00c80e90d5624744228173102a037c14c801900ea18240d2870f035e189c2248852835f006435583e51239069606f83030476020c03a892f00321d3c4fd859f0b3206843d9863282ef006407486ab073200741c8802302ee05d412f816910a202bc08f8eb11202232c0538c79191207bc15788a505ce04320bbc1750032097c16a8f4e81d3020c03a8927133a0c44074829b05c60cd207dc1ef183103a64778075124e020c4ce83110032005400e80e9057a194c163891b066a242c44182a51c3620b403e812700d22eba074c075124e23bc2f580e901f620b414585a51da60924060895702fe04341cd838b06721364173813f115e102456586010b0903ee03a8171124d03a603a892701d205c441640e98106267419b80e901be038442c8a1512d503a63a586e500ea249c041899d11de05d44bc831101d20a2c19b80fb02020304061842f12ae25ac2018ed9027e09c419a40e980ce01a403588831282152c3d84083810601d400c81770d3e03a44934177810601d4495801901d31a140ba825e810703a4420847f0106262c07482a712860cf4391895a810711fc07480190d4206944b98f2b02ee11fc47683e5127a0dac4a88015003a008c41480db087e030c7268549010621f40378b8a834b03a442080190d4203a415381a5035e0764391894c83b303a4795817706d60a9c472881d004a005400e833710f6437c4398083030e01bc5ca41af92720dac49a41a580321a8407482a70c160ce419b833d1272393428d85370a9224fc43881b31e56238c11c8289030e069449b8ee92086128406e8819108e17c41858742834b0064350833d1272179c31883e9035e06940bb8818835f135430587c10b76176411c823b1182238c47c82d32111069638c80d881d31a1403a8019139a03961b5891708fe038e1f28921016b0cf4489407580320c7c03a86850d46273440883e506d611fc4a1895b067a262a03ac0e51342006403a87c7063e266414980b5131626f44cc801906720cdc294833d12b603a43f287f10f7a39dc0d28d7d10ba3dac48780e30eb225b2071c6090862038c809801906760cdc0d785190c6606d41a581a1082a121c43741a58b0e167c2cc81a10c6606d43b440e98a52178419b82750c4220bc2188f8112d902d605a8019063e01d407289a1054218cc3e3899905260694074867b03b2189c18d859f13ce1a646be8643090e127c42e890f12da0bf411d84310696038c3ca40b580320c7c03a80e513420a8431987c713320a4c0d280e90cf60764313852f003a0e440d0806d03ae0c842c38d7d10ba02d416d43218e6a1fc439687bd0a0e142c2db83610c410c5e417904312d90b6e00a801d010201b419042a18a6a14520ecc1b3036218cc0ec81a081d3006419d83371d8618cc07481b511a60682074c9990032189c19d83371d8618cc291854105b603a44ad8f81054210c44b640e98a4610f419b904301d10b6e4cc80190c4e0cec19b8ec30c66148c2a08609105e1124150895b01fe1fc416d80e981d225b216dc337093e2854464885d0f5a243a150c54106760ce43008e651d1213ec2be890f02fe06742dc87d511e1069603a801907ca1f1a03ac47f01ca268412c899313160cec19c80750a92151c4438943067a256c2fb8e89034a243a03ac0e5134209644c987dd0542250c40f88f11316009400a8887035201d2150c7dd1316009400a835f067a256c2fb884b0352162212cc5370a29095e2a38996834b11ec417829100de069479588f0834b14840d982bf0f85060e2fb82570fb9039600c833b066e1abc18b80e5034a209c2d089e708fe25d42df864312e6212c480887903060b0c14781b30a42151c49c89d708f6209403787c311d2095e15080d704ae24a412c41a581ca0c5c1b5847f07ca076428488d90636167c4f38d7d0d3216fc3178643090e3a3c42581a505f60bf4251887312a620744a488fb051e06cc070843305b5128e19e887d130620a44b28905051e06cc070842905b70d2c11d8794834b21c449a893d103224dc47c893f051e06cc2f480e10c1e0fa411d82f90349039618b80e509e20dac29e82db07ca11fc28442db91b2128c6be89890b7e18bc74783e508fe) (ReplayFast.packedGroup 6 0x1d2070c86d110e146c441830d0526147430f887d0fce409c4aa874502fe21a4070824881e70b8410d406b80f60cec19b80f30b5e169c2d6806b00ea0b4c28888870622264c34a85bf093a26642928bb300da1ec44a140f381e6053a0cfc4eb09de36ea0a7c14f02fe01ec19b806b00ea0b4c44382c7062222cc3c688f1030e262c81381011285053e03d80f300d60b4c443814f0a3614544c985210a4a262c23f8998829f01ec079806b110e01d419b810112860f943d8884112fa14e429f89991326262c0d985e11ff210b42238316820301b407fcbab06c22eb2079c4d30b620c8a041c19f01050386167888681bb0cec27d8e5f09e902e62fa8015003a020403e854309b90276447828d115d020e19d860280f707ac04e808306720cdc3d8806707ca01ec4b684191dd203cc08d848701ba058c42e8ec511b60c1c053814f0e4a1c0c05c407b813a07ac041833707ca25f43d8807b105e019c19d8ec313260ce4070842f046e266414c81010e1e1c4438c8e770fe203fc121897d07320e2c19c82a11f2a1774478840704ce1002121c51d131618042038139080103fe4cc829912fa10bc070860d07320e2c242895b0bc60fa455e8f9b01fe104c34e825f090e12e4281807506221a5c5b4862f0f4d08de3d8807b105e0054011865704d61514121895b11e2262c23380c31d0107ae04e808306760cdc7618943046e07ac4b684330862109441789992082256a0f5c015067200740f54237813a250c19d83371d86264c04180150672007411b834b12da07ae8218d3700fe07aa11bc943066e374c28f85230a8a266204ec06b09a602720f5c27104fe07aa0edc2d903b6110421d897883b72094153882c82cb05944108321103905960b28321085e25320b2c9610876252208dc39906720e4419b841901ab3ba407984ae813b0e2c1c883e701060cdc04e807b06f502761c8806b0b5616bc041833b066e3b0c1cc801d02361b3c35f832f06660c3418080af095e08dc1ea809d1b0a0c0c4b789610926213204ec0830722046c1cc806b0d7e0c0425783d50b560cbc00e80af046e05942d786cf061a0ccc19d83371d86076c04e836b01aa228204ec30d00d60ccc1818315013a0b24176821e8593144c44741db871600540fe897105920284615881303b623f2180c16902350aae19c833701e610820b2c08300d616bc08d86cf061a0ccc19786bf0b561a7419d83371d860aac77183951dda0e741ea896712de20844b0896b118e18c422381650ffa0c021eac339066e10621cac06b02360ccc15586bf0d9e16bc041833b066e3b0c19c85bf09ea0e54091839d0832087c4b3896b1142259428e85ce873b0e641c88155095d0e56035811b065e0ccc734436b92ce25bc4b0896b118e2594426858b0a3a124c70442ab810601ac2d7811b0d9e0c3419785ab1dc60aaa186c33b0bba177c2f384f5130d0aae1c8839900d6046c35f840d09520ccc36785af06760cdc76183390606361418a82ab061a16fc7298139080d0c561cc838b090a26dc6f586551be90aae035811b0d7e0cec19b8ec30d9e0aac181c1db1062123441241db85b601ac34e81db02ca1f9440d830312ea2604465863106010c0e246848f02d2218216dc99d091a25e2155c391073201ac08d86bf081a12a419985af1b0a049c6da86551b51059614c861e823701ac2d5833b066e3b0c0098339003a05e408d86d305b6184c18e8aef02ca0aac2438f8d0d1a055411b85db0bba0aec035869d060603840ed836b062a187c3f787f10f6e3a74260891d071b18ec46542ab80d616ac08d86d302f20b6c0b2838b07220f9c2d7808306760cdc7618f1b0b3a16fc27a88d306060dac15585df0bce261a1b5c2990522249a155c30303b603840bc82db15de01ac34e82ab0c3e0c564c889271216235c11d81b509fd0aae0ed83370fde1b941554303902a20944168813101e10b416185c485570bd4132c06706f5076e21a842f12f10596035869d104225844b589190522177c223861f0fe23a7431d88d3118d046e1c5839107ce01ac34e808300260e6c1cc833b002a0ce401183370c220aac32b86bb090a046c32485db0bba17e4121816504f63f44774836b03b625744a6881d085e0c0a0edc32121e505961c5839107ce1ec40bc806b0b5e004c1cd833903b6079c0b2827f024604940aa82650ea2086445b880d11422274214830283b705e4035869d02fe076c836901101ba056418a836b92de208448c894911ce030c1668acc862b0c54190894d085e2072190c4290846209218ac3031062257423388f2860743cc492894c82df12342368dea82cb0e6419c801d07220cdc0f3908b04fe393c77484a902c9046e0bc831502360aec155816e828f051c3ae893f0a522642180c58b0d11020e2a58301071616c42d4806b01062684188893b0d310c062d8807485fb3adc19442e7866e13bc6cb42db86720cdc74342d5935a393a03ac07500d624aa169c06b0106268206fc06905a63ab406f885885a73ab4746882c859f21a4166886c858f05fc46842b3873a0e52156c6bd11550a9e21c82b2854b0eb437342a185321e42145c33908c10a261d68798802310dc0084275859e29aa074c03301d109a601b8d4c81ff0a6407f425b8bc627da12cc6cb15ad095e2f9825a84730fbc252406587aa01920f7c3110d71))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2135c26b00d5035e06b814e851b0bfc17e40fb80d603ec135c2f31d4d03ee0eb801900d60cec13580fb045b15ec2d884f481f701d444b81d7003201ac012801501f60bc433681ab159503ee0eb80190b5e075c00c826b00ea225c0358025002a06b434088f70b8e2b2c4b881a7035603ec7c288bf02f244940dc8443045909ae03a889700d6009400a85fb0bfe19a4332892111c206ac4d881891811075e03a806b004a005434e81d7128a18dc1c7801304be19e43a481ab04ce248444b88e1159606243398c0901e634d2133c06b00ea2514009874904d61ac44778267115d09ae03588a511d2099e56582cb0ce604320ebc06b1c6e01ac2f9869d00261d2423f81d684bf0bcc4bf41d780d617cc03a81bd0d3a005400e826710da24840eb881500fa097c037806911c2061c5c942678be60cec19c80130bb618f434e825f04ce25fc052810d0bde0b2c2c1889284cf004c09b82f305e2198406f80b5159634fc66383ff1139097e23f8e37004a00547d8862912fd0966155896a84af16bc0d64243855623f211bc487055606da114c1db03df0b6482181ee842725e4211896a83df10e440b41eb8bc2147430e41d780ea01ac00c81d71caa01aa0ebc9b9128906f63088613128906de48c848d125d06c603581978672084a070c96300d5034e06980df8bfa053a03ac06b0d9200640b4817102ea0bac03a80e10bba17f42fd85f3129a20744a881db12ae1a944ae8fa11236231443981b10a56037a070c06b0d920064009817500ea1d24070814f129a2574352894f12ad053e19c848308110386009806b0e920e4400e8169015e05c40ba8075002a0ce4011813920fa0e641c884af01ae06dc4a6884912ba2314249814e80eb01ac0128075039603842ff82e51d7a256414d81390d9225fc33f857b0451038603586c902e201ac175838b002a05a407080a1027a25fa070c0e1032e0ff41c8801d015e01d40e5801500fa411a0cbc391003a02bc03a81cb002a01f45c48be702df02dc63640e1802a008c1fa817101b502e605a85fb015315ec27e409b888220c4213904312dd01d604d80750d3a01ac1c5833b002a0cdc0098ec31c6e02a44c880b903de03844ce8987067a25042a585b30b02028445787d911ae162c5ad8c311ae21984079c205021902e6035833b066e3b0c05c40a980d6026c19d83371d8601d434e80a901730bac35940a980d601d404d80a90d3a0fd407082eb017103862a0857b0b6502e6009806b0e9238dc34e8025002a0cdc07980b9035605c4754813902ea19fc0ed80e10a9605bc0de40e187160e441f340b9832e01aa054c06b1c6e1a7401280150b7a17ec2ff80a90172038407981ab032f1604427821e81e71a741518335072200743e8838b002a0ef40f3903b0a9615aa070c01300d6009400a84d905d219840d585b31596152c454833d113102e619d83371d86004c15183910d66168c1968318815301ac175891a813701ac19d833901362224309863703de02a443c80130b3202e42ed887f0f7a17ec2f985ff0fca21f444188690a3a10e47ca40b98b0e18dc309833b0672004c7d085990bb6219c43f85fb0be606d443e822b1105026e03a806b013621e4054c3e500d621c419e887d0af6096203dc47f07ca01ec43e409b8d3a1a94441847f04ae21f42a3807b867a21c203ac06b0d920062035c1eb00ea01ec00a801d00d601f4040806707320e2c19b80e101361b3436780b90a8e410405484dd090a17742d5819701e611b484a40f390f225cc474891d036614840c380f2832f01ec00a801d00d601f4040809b0a8e13742ee80a9208202e403a86cf01c216bc0f5806710e6245c4a888e5036614840cf80f3859a273a04dc197013601ec00a801d00d6020403a85af00fa410c19d896b01e60f9429f89791cca108c4ab40f3813601ec00a801d00d601f4821896b1106065c07081eb00ea019c0128339130e1484079817f03521eec4ab81d308461cb44bc87bd10361b4435e8fa5124e2674207885e81e7038403d809b110614840f581b3002a0074035807d208625ac0cb80750b5e019c19c8237030e0b9c0c288ef081e22bc3dd80f312ae249c211828f12f2075c35e872d133a206c42f42378b62350a0cbc0750b62065a11acda309de34f20cbc0e100ea0cdc2d5816f9b1e36842828da481c3026c03d8015003a01ac0408075048616bc01289910172151c4c180a9033e06a44ec409b80f6005400e806b010201d412185af00fa410c0f5869d00ce177c04d80e1052e08d411b8da302de146c29f819709de260a0b7c5af0b5605ba121c33b066e14e42d58510846b0a5c0d98525046a075a11bc975085a259a0b7c3370676144401280151b1e368c6d08da50a4a14ac556898303fa409c4aa81a281c3026c03d8015003a01ac03e904303d601d4040887510f210b40b780e11b4105be2d8807481c30cdc19d85ab0a2221fc43c8875085a18642d7869d07320e2c1c8851d01c221f435f8e6509522224439848502dd026e03d8015003a026c03541eb80f6005400e806b01020f9403d8015003a01ac03e833912fa041c821896d03d610b42118999137e256a0f5c06b00f6005400e807d020e03dc040835f07320e2c66981eb090a04f409383f5184e045468441eb880643cc4ad414f814e326203ac07b002a0074035807d02e2) (q (ReplayFast.packedGroup 6 0x22144908083004a008c241806f122e23840d480db170d0086041807500d60e6c1c5833b00420e443358019037a004c779409d810604f4010833b0736020c03a809d037a0e441c5806b0186004c77982bd0d3a009400a80a5019e12044a286371d4a087c0d540cf80d60e2c0128015072238dc44281a90fba151c1f340a580420cec1cd808300ea02740de8391071601ac06180131de60af434e83390442029413385b50be607442ed85ef0c7a0b2c44940a5814a1202061c09d00ea06f4041806b06760ce4009866302190276041806b06760ce400c86670cb6004c2ed8483013902e62168b6a813b006405c809d0c2e184430980c3019e23a44a6898112c225e4143810302ce2142067c0190c2202e404e808308d201ac06782930986069a067c6130c2209f406f81270481030e308861703de084c16c40b98172030c30b8611136e02e41cc8391166e0054011809d01b601d4041806b0cd619bc5b28b2516d62db40bc813d024e0ea40a58b0d165a08443f140c380d6020c32d8667136502e6041848300d5027603580830cb6199c337833b067208f42ed8273027219f2041c06b0716005404e80a105e6030c11e85ff1f0a035c177874901ba034c0678149035a02e4041898110622574444829100d20ca412287630182267c0878abd1339020e06780c3047a01ac2ff8749002a0e2c04e80a105e6034c0a481ad0172020c7c280dd05de03844128879120225cc03480fb100e175a070c06b002a0e2c04e80a105e6030c2ff80d3019e052411e8749035a02e40418f8501ba0bbc06b80fd0522038414688fb12a221cc07880fa81fb204c404828f06521d7c40d81110e2e2014243848d05562082070c06b002a0e2c04e80a105e6030c2ff80d3019e052411e8749035a02e47c280dd05220a3455e80fd00d203ec12280e1121503f603580c30716005404e80a105de0bcc119888281f70a4419c833700d20ca412287630ebe0304389881b0cfa043c17a871704e20e844b540cf81a601ac061823d0bfe1d241c58015013a3e1406e807501420bbc06b82f3123a033c40a891710da24bc47b829501f620044cf8713157a03f449380e18182043a061c075018600541c5809d014201ac17980e1125e052435a867e81c300541c5809d014201ac2c0868500ea030c06788f711c2247403580150716027405082f30cfe1a7407d8801133e046c48c80e109a2249a07dc635060a1a14088868b046e2112067c06b002a0e2c04e80a105e603ea061c06b002a0e2c04e80a105e6030c474828701a6052411989790bca033c12582290c3e1f9c3f887451d3a053c48082dd0719053e14382bf09ee0922067c0c301a6006403588e90d6a260417f80150716027405082f3046625e42f282870b7e18f448082bf029e08a474f80ce829f01ac0a780c11599034e03580150716027406980a0818701ac00a838b013a028406180d38d3a097a061c06b00321ad404e806b01a6030c2df862f0c7a02e406e80e11356037c06787e50fe2206c74e832502ca0afc479868b0222121c246883f0556239a0b2c9110d16121c249848d0486210a070c06b002a0e2c04e80a105e608ca06ec11b12c60592067c61f122a188c2f0851b01ba23b2061c0d3029201ac00a838b013a0284179824b019e1a042ee85f31356076c06182dd01720ca43b1899f0c3e037a061c9ab002a008c06d80e10ec61d1c4cf861f12ae23bc4c3882d018617c42778cda81c30ca431d82ff11b9037e47780e11215034e0a480df01a50526035801507161fb404e40df80d600541c5809d01420bcc11980df0292038447741498c7a02e414982fd034d037e03580150716027405082f3046618f405c862f0672242c46f80df122224543f2881b0d16121c2468b2b11f9034e03580150716027405082f30d0217cc06988ef01c2242c07dc1231cdd0386143899d057e3e7c3af881b0e2e044424382db04b22162069c06b0be6177406982930452187c3f88e9d01c202e419440e1852601ac1c58015013a034c114861f0fe23a7431d80a104ee0b7470c883a81bf046c4b188fd084623ea04ec1d7003201ac19d8339066e004c36086b501f609ac04e8ec301c2052405c819d11de22bc165810d026e197406f8b4916460ffc4ab419d85260ca43b1899f034e258c0ed819c834f034c0f7819d922a187c2f188e4829301d4035839906720e4413b82df02f212bc08680d316560b2416588ef11e6239441f82c711cd038603a806b0bfe0bc47c28a8d01ae05e40ce827701720434070890b120a241c14982fd03d50386160852d115e227414882fd10b502e617f82f91221027613580fb03ae0064035833b004a005404e85ff05e202e411681a6817301ac2ff80190d6a1b040098255015209cc1428659159622bc43288b711520a34466409d84d601ac19d8025002a068c05c81d701f609ac07082a3004a00540d1801900d61ad4360801300ea0ce404e814904ae0e742df8665054e27740bc8b2b059226c460442c9915e22dc44e883711420b1e1498102813b009400a81a300320cec19c82bd0cda197456586150d06027212bc1d704d603841518025002a068c00c806b0d82095c153c1490732005400e80230c0a047c03e81db02a22e5c64280b718150a8e0eb8019071600541c88023066e036c08383e7054316c41bd40a98676) (ReplayFast.packedGroup 6 0x100c55142b58aae069214fcdbd044a35b2108c21112bd06f607c816194ea103c14f412f82c2413409780b3062606f2041cd0d010635aa155c645055506f615a864503790ab628290168557191c06142a986c226d2153c209154d0a8e7bd86ef10710a5e36b8358852b19443298dac852715e4061429187da1212147c45718010a367178f9284fb09f4552428793e63cac72b8e4b1e990a161d4900506b505de3278f9302ee1bd41c290d0804f141405a8c1880370d5c00d802684fb1114062427987f20e1a13bc36d201d09d61b6827389d20672135c03703f5099e3b58b611831097e7888f3a84bb314c601871b17e1096e788902a84b31e040a9c6fd1fcd0006000815284af3dec3b5414786da051a12acfa71859092e6d58fa71b5d09267888728848b41ec7be4243877e3de453a40ad815a1ca2120c35f20b108fe1d383f906ee0d84789423d82da1e8c78e423b86c22352035c04f011a0efc1b0837700d63ccc11f42379ebe2b72105c3ff04163c72119c0210a6100261028008845b2fe43498641018508ae7c98e43045506f60de8e69012e030a115c3a708e1051e1d6814684530eb483341a5811e06920eac3ab03a9084e14882a881af035c79e406f8e9a01ba106c0130955082e1d686ec83f70ea439c4141811a05020f7c3af0a0107ae0b9808483cf28c450886a3145d07960868c25040a359203bc07703ca2a1c77341e595722adc34f8ab483b700c401d803716e1009e1f8802683af0c7403641d5806e3b520e8c709150e2bcc3518a908397185c82a41c98392280413a8a6f058a29ea0e4c31f14da28020e1c4eb036506f632382b4837700646d5861b1b3906de35782c31b190636086824718d9026e01e817b031a0abc04d41b3874e06da048c1b31849002e048800a836f0d6c3d18470836b0ffc12e41a786da069a0d9c2011ac906c625c84550359045e1028116835b0ffc01d81828357215c0bc41a789d606761d58b5e81bf037c0f3419b875e115c7ee4101812204020ccc2d70219040e1059058820300e40bd82af03fe040405e8102832f3edc7888a7481c3038420f418f82be1a420c3c3bf081e12dc783418187f2060a0b2c3f3017d053e8958c4707fe2faa079c0f3173505260798d70828f0fe4274833e823f2f8c0a68bee81f7157407d40cb817a032a08dc45f0185044664a83f9192d043e28280b4821736b472f8d3e82071b7c1c2901a820302f4047817b055e1b6438e87f681fb0ccc00c40fb88c6030a07acbfd025a2f9a078c4df0fad03be077811e816b013c05a4015802a1f12072c0151e11038e00a81c281c3005407a40df802a06ea06ec01515c1036e00a835281b3005471d40d7802a418a069c0151609033e00a83d8819b00547d440c7802a1652061c015074502e600a8198804f005401340b5844a15640f240a983fe3922052c2af017a3f5204ec6470571026e393873703f5020e2ac8457055e04640fb407b83fe063a03acc4d21e5000e0668003018d01be00a8f6b07722322036c0151dde2a1434b406b88aa1f2a02cc1810da9009602c81c8804728ac514852113a90086106810c803b43ac6788ce8802b0cec19c833700d6008403780130106008c30883e50be61b0c71b847f1c72176c3a480d304e20a14317863d0a1201ec03a8ee90c16036400a8937127a10a4052401580de0084011806b1c6e0f94069807b002a0074361807f066e0402011c021099e020c067806f00d6007419b80231282255c06185fb0152027473d8e2b0202220a011c083019e01b403780190d4e008c284895d013602e2011c06f00d6008c06e85a91d81008e05a81cb01ae020c067806f00d618dc33c80130e9217fc01082ad0d6e12d432583990716009400a8023066e051c06e88c91d821a5c2d3811f01b619fc81a81ab03fa174c17d8bbd21ee271482e8d2281bb132401040db84f23b4205ac0d700de01ac31b867900261d2406785c30a9e12cc05a8d4281af01ac19d83370b3237440cd40b580de01ac31b867900261d242ff80210ec202d2069c015003a0204041833710e6040449a40b9802601ac2fd874900de11fc05c40c392820cf44c340b9928e01ac2fd809d0a6a15040098749133a22244ca85e3036627d2052c33d0bda23e449b823b07d20bd438787150dd21ccc27184e703a501d640c833d105101b6010807500d601b42fe89170bf6038a036c02107ca030c03a802100d6244c036886d0a8202e2036c0750186244c069892300de0084072892700d6072c14b806d0a9e02a40bf81d50e6a1fc412d80a481a701d4010806b0a6a02e605c89208187030c067c3e50041030e03a809d12420084035891301730cf4052c197122d0276035833b0ac9020e0d8802080df01ac363802180ea01ac04e802100321b044938075013a008400c806b0106196c333891d07320cec19c839100261ad42ed8617166e24640db80b8804301d404e808300d60cec19c869d037a004c3318021128a249c31b87491f423a942fe85ff117e248448b822911c201bc436852b030e1252037c09d00ea1a740358013004225143a485fd0676020c0de83390cc618dc75289210bfe238449382291f4222fc48e8469066e3b0c491872f036a3e543f287ef0f7a1edc11585871d82121c25f40218d3a01d404e806b1c6e21b4085881500d2005400e807d0042))) (q (q (ReplayFast.packedGroup 6 0x6241fc84bd014e0104083805702be0e241888178814f100c52980a713a205640af8ef702ce02120c4c0371a7e36b42a9820f09de41a42b683610f9236443b790e300ea3df20c2c0211812278c61783f90aa63df4277900480ef00cc03b818505e620f40c482c102420b3c17182eb86da0dbc5d942e387f207bc25e81da859f02dc5c742c185f220f20c4c0b717662ed41b6820f005d06161e4808d00421e5c6168c0916e60b8427583a7007a0fe4167804b0ee61dd4370808700e203e45f3812117fa115c0ca8553185e16bc0a7c2eb0a6501de1e684c9029e0bec17e8077076a0f9c1af83750b5e006425e8185024206241608d068313062485c41af844a34020c4c1372239061603a8403003212f41af803503122b540ea8185223906264a5835f0aea030c2298182830b06140c489e514ee395c17882e315b22b6c3568a8a80ef0bec17e84f900ee0dd48718075080613b46dd819f06da2a8a03bc03500ee36546dd8ebb041e06ba17ecdab075613ac1b68f1f0ed61ddc0228d9106ea438c49d807508060ed427c8aa285f734fc6a183af006e0fe41b683410ed61dd43bb86f9008a34ec1ba90e31276331c1da8e7d1f25053e0108c2d18120db41d382cf0ed61ddc0228c2506ea438c49d83b5029d0be605b8b8904022e6a17ac4970d0e076a179c0b717250bbe25e801885d7186c00c42d1988a0b345fb40ef9f9a03bc25742cd874e02b2146c3c9011a3de4022423b88f20df4239420184020a3479a411d89ca2eaa019c1390065040e03b8db31b7608ec6ca4077859a0472019c46900ee00cc08182ea834f05340938cc2820711a403b80b708d201dc01981a717260ff427685ad176900ce0d3803307660de4127893b0b5a331c6688cd70476336a019c46900ee069c2d885ad006604fc1278019021a03a408183611b2d00ce2d685b1049e00cc1fe813f075626c404f81d50dee0d842588d511aa61f3c6a541a788d201dc16881a705db02dc5d942eb816e2e220d3c46900ee02dc234807705a2069c5c9421187620842168c46900ee0b4412781a719b236541b0810305d304fc08641a7827e069a166c20f05990b9e3bb8044823b04746cb41a7a23a069a168cd43049e331c69d83610922011203dccd3021a01ec6b342cd807a0db486a425984b20112013d0f7184a009c61640ef9ed603ba0edc5af0031042e0208e83204a016c1ba902d06fe2a84054ca931c2901161b3902a8043042c03b81db192e008409d8e5f1cc2048c0fe80451b3a04d45d78cd51b5a04346b48d0b01c208940544045808a04d42d88a7106f2078476d8f2715a238d40f580eb21be367420180750855008609d8d3f026a16b42d88dad00ea0a5401041db985201de09e810b00ee076c27282cd16ee0d9461c42cd86de0d845ba41db849e271a0d4c361187901de09e8076823f116401540e187523eca03bc10b027201da062c5b1003101de03b8b73024e16b40ed8bfd17ce309c07c83fd017a0314385877105a101ce07c83fd017a01cc7a286f080ef04f41bc85b1099e093c55080e1027201da070c58717b62f645ef871f17c101de127813d184a04f46138379099e16b476e83971542093c2d8813d0b0e0b340f080431e4e3b6c71a80e121be04fc846812702ce05c40d4857309c213cc08f83fd007610ac1a28483080e1dac2e887770d263f0403b8c5e859b133c550813f05ce049c1668bef04762fca166c03d07fa30ac1bb823b0ef23624602870705990b9e2c38c0f1bc6305c20784bb21f10b961b78b7a85c30db41b88b7685a33dbc617410b82161d6c09c810a84072bd44bb822c8217080c2c382d105c2335464b8d9d1b5601d401d836d00362ebc07c804b05ca042c52a848885cb388486b877503fa021c7308ad300e1006e04983cb007e016c1ba812300350b861018c2905a304f41e5824f1dba0d7c5f38b73184e049c5fe813f021a0ff407c803b00e61c143858e270ee23c8c60c837d22090ade7b582b71cf1080e168875b04050b461688202842702ec380871304250b460a18c27185a2f5c6128367004d0b161128c188407080c1708d9105c22ef42b082c5192e33546d58075021640ac01d82d0858b2f74629850505890b8609e8c25027a43dc616802717ad089e8158f3b17bd080e1138d91044e36ac11382e1177a080c6d642d18ef213ac1684203955a44040fe80bb1cc2407437f8b990e82080a170cbbd17ba314c5f68c55188e30ec89582e0844f04f411342e180763efc81542d18dae0d12113d0f7044e30e46208be9187e00ec2a983a909d2435c1fe8f230ee61dc4258870b0ad2049c09f8bff186a0b440654227a1ee309c6178c2d17ae2f9c1d482dc84070b7c18783c10a0a154c2c6830909d20ea471f8f050ee6013c02984b10406089a16fc4e907521f4a16ec25b1e450b6e1bd8aa085b313141e6845b206e12a40ac8ed91dd204fc14e8f5085a71c8408642cf807a3c7c1a08c4b07f2314a03dc4eb00f50b3612380ca852b043414a8018848b116412242cb98b231240a38c50859308946b342b987f211320a7c9af09f2053c15c42c7840e3d6a054d0b10ed501ee0548dcf00f50b1605a8c1c854b0a946db418b8e56062a161c0f902290b061fc81ee848b02342a98f2f0935008601084ef0489099e1338fb6857b0abc1038382813707340ff809a8573) (ReplayFast.packedGroup 6 0x154c0138587008a08cc1248189042213a4017826913961dac095877720a60ddc6834211831204e46d54189814600841d4821103123652108c3a906ee02b43bc821119b109261b683611b2908ce6d982fb1b261de4108c6d71fd1083661e8c59059603be02787ea8157365c66d83511a2102a61bc8f26808b0dd402d8e83204a40b4054807e806b12dc4c24029874e0f2404685530caa09e2013c035004e16b4568835f027616bc09a84c90776028c04c802108d2024c0228019021a12f432983f908060dec56d85810aee388c32f802908a6098201ac02715a20d7c09181350146026401083c9006a35bc66d80ab1a2100d6013813b0aa6009c568835f014602640108135008a048c1d383c9011a00d47db87730ed612c43a9845701de04320a0c67f041903be1d38655212215bc0fe8e6119f500d65c78553079206945c44027806a16b402282eb0146009c05b80ef0146009c01a82e3008a2e3c0908b8920ae049407940ef806a028c01380450b5a050201ac0a3004e0eac02283c9011a03bc108823306de2ed42a9803502422e3c22b82790c9e031201ac0a3004e0114119836f176a03bc01b8b89006a2e3c09280371fca0432119c0a3004e03bc1fc8045201e1dd437c80b7006e2ed441c8b9a8423011417580a3004e011405b8bb5176607ee0178209173503be02280ef06be0dbc5508bae81df028c01380b70146009c0228baf176a04e41d58b891e461dd437c821105d102ae2ac81a4808b028c0228099004200fc1198e5f0276388c2648fad026a048c56881fd06be0de408680ef074e02ac01d82d70caa07ec68742338146011404c8021007e04f41fc83a71c4613247d6813502762b44201835f06f2043411980ab0b5e16048768018846704342a990c7046619541428cc6841b431c2874073806201ca100c043050d07b61df90ba80d70e9c03541d9876607620f4c36305bd07961d382a881bb0ed406e40d9876a03620d7c57f0419050617680b7006e0eac5d7814102422e3c5cd822503f20ba20a0c36d171204fc0799058821f0f34264804300b640b41ba8e83204a41241f38393082e0ed42d98fd10b9a3872022c0270066004c022814108d20fe426483cd06f216c41f38f2700323894087414183c2010c2c384c9079a0de42d8902d1dba3c9c02b8d9101ee041c685836119aa01d408a4045802600cc02180270b0e079426483cd02820fe401b83af0b0e08c40d78121008a0ed449d835f06820b8c3b58d0705ce343a022c3f9006e0ebc0228d951ada36ec1b0820903a906be1e684c907f20ebc2348587080607a405583b50b5e24ec00c805706be12f417181af14a507a61d781891b2a33646b683610412415a0c4c36d005e0624853404587f20f24046836d06821dac3bb80451b2e1ffc683414180b605020f2c0270b0e079487181391ad242546c88bbd016907962c381e5049e0dd46b48dab080601d4118822506da29120f2c0370756161c0a78aa1024e0d7c09f810d032a06246878d6d053e07e20caccd103ca41620c4c04501221de414b8ccc829f33546d58d91177a0b72055cd971b76336c1248044806b154c1fc83a70792023422b81a5017a00d43a9870d0f3a09f2013c027029e0f4c01083c9011a2dcc1d384c900963edc3b9876b0f5e1bec60c82250ab202ac3a9814b08a612bc3428590830b0b84172414f8042053c6128b7305822f9c0908bfd0eda0b3a0a7cc2d184a2dcc4f48044804f004c01980270a9a016c1e980430b0e13240a0c3751d064094816904912760e4c20b8e1d076a3f442d94027802600842348033004e078426483790b622c2c49d808500320fe4087c3e3020e12f405341039b26365c66882a71ac903be66d8ccd19b21f6c668409186ce043a03bc3af1f89015e0aa846501dd00d61d68140806700cc02b80770206053c17c80770206053c1e485b1003212f40c283f9006a3a0c2d6840d0122115434384970f521e7c48f409189da36d201ac035075e0f240c48455047e02446b28225080906266c98ebb0ee61cf479a8d6a830b16c400c83790b0e350401b83f90d0e08fc69d8e8321c616b40f684031a8a433c554414f907a0eac2d68188820700841d385b10b5a061203bc077020620f4179848b08aa0bb41fc83ab0792023405b84eb06da06542ac8b9a820707a40108c2b0f2e30b46048b7307f212dc17084eb1f6e1dcc370810309a6053a081c9f121de279203bc58700ee0bc41fc82f502060ed417f83cb204a0dd487185af07ce100c19380191ff633641008d6c85ff00dc17f87730ed61cf43bb8f3505f608fc6b242ff87f200dc1d58ebb068e13ac6ca42fd8ed61dc43bb8e41123e0bee6d980451b25040e17a83f9006e0eac04684f90206067c1ba90e3068e100c3b58aa306da36cc8428dba85eb0fe401b8d411a86115425b836d03050bc66d58d3f09d60db413487730e7a3cd46b44077879202340108c2b185a302422a84b707f213ac1b6803d074e0d0c0ca823f0ed6154c6128787185e3a0c20682f480af01dc019801300ae0bc441e82f985e60fe42d680b709da2ed2178c3c9011a00845b983a71f6e1dac1608be702422ff422b87530aa60b3e2d68c2e85833edc3b8878f0e160dbc1e684c901f200b45fe8fcd081a0ae40afc4bd0189015e1e684c906f216c42d683e700320e9471283e3030a)) (q (ReplayFast.packedGroup 6 0x184c2cf8599018e005c00f9049004a04140ac882302f1019608e8db480c701941af806321c6041c793824880c70d7c1b680630b520922031c3cf1dba3b6c0218fa700b640b40e5812b020a045c0c7801300c5064e1fc83fd19dd045e0468cd91b5636cc06dc3c7032901962d480db00ca04dc0908971006e0eac0ea83f9021a35a408b8d0a80cb0eac1e7840300ea403c3b587710eea1ddc3c78e410df201940c984c90b56080400c81a90786013c1a7840d1f9a1ee40d9847508a2343a0d9c9c912be33520d4d0a719a23e4c6c8419383260ddc6d48d6b19ae08247c9419382063642032c04300b60dd47419025205a04ac824840d01ee04144998ef900ca38740c9818f0016403c551877109d21e3c1258cd9138636ca06dc043099e093c1d981390b5216ac00980db05b2116c48486130b3e16640638017003e4124012827f020a05647678179027e246a012d06d004a0a0a06dc3ab01b606147918fe919b106163b9876b09621ddc1bb8d6b21b236ca06dc0db07fa334206dd0a7201e1dcc2588d651eb63652032c3cf00b60dd40e5812b00ca3be406d818f1c51009e6178027005e16a40c2418f89920e4c0c74027804e2dcc8718139024204dc60c8c29184a2ff408683c30451009e01383a90b522f9c79187730962306461682c70219009e09f85a907522f9c791877309620ea460c8c2d1852155c2748026834f12f40c14027a192009a0cac455096e0fe41d681b30456158c7c5418986ce145a06dce8301b640920a7c00b1b3236bc6db82cd19b904ce0058c5717ea31741668c4282570dd478540eb8b520b6a048c4c508b63b8481b408386c20db46f24033840e194472e402f938e0db412a40298aae13a401e90f4804f16ac00c401b819e164c812400b801602dc00d800b01d600bc01483f917362d842d6876b04ee2eca00dc00b006e03ac017823f096e161c051802700520264019801b008a16b409083f9049207bc683402f8b0e028c013802900160264019801b176201142d6812101d6002c1d780271ad6364c6868db30ab2115c146401b801600dc075802f047e0fe41d783c9011a020c00d8b9a8107002c0518099006603ac1d78029004e161c02285ad1b2a334417e8358805f028c005809901d600cc1d78029004e161c5d880450b5a00ba00dc5591f15002e07580830052002c72f82670035020e014800b1cbe009c615400b803603ac0518033026a002c25b845506de3edc0d6876b16c23332005c0a30066048c05180330276009c6c281350036012c0758d6b1a82335c0058d0c803700a400d8e5f16e6006c0148e5f010603ac0138587008a16b4090809121ee04ac2ac83c9011a0fe41d38f8a8257306c17b8bfa812330f462c8091183d020e00d80eb0052009c051808316e603ac25b84690146100c8958029076a009c2c380450b5a43dc11882c51186291452983df09a608b4168868714ad020e2c38b7917de0e9c02285ad187a06a462c87291e22089a00dc0a30066048c041801b014600cc09d813517262e245cd82d3171d006e2c380a3006604d400d80eb08d20f240468075074e247c7c5879d0ab21ddc1bb8d648107009c5d88587014600cc09d80271b0a04d4075901d0036048c0fe83a70106364a075c0a3004202dc09580eb175d04ae0518021016e04e407580a300420eac0138bb117122e6c2ac87f5024e2e3a075c0a300420eac04c80330052009c2c380450b5a03ac0958133024236ac6c88d691a16156422c828c826704e4095c5870052028c010809900660eac2d68027008a053c2c380290146008404c8033075603ac2d68027008a09240958cd1032a359409985590fea341a095c0290146008404c80330756161c013804501d604ac2d680ad19b2069c12c412b844a35940568ccc81d7009c6d481390052028c0108099006616b42c38027008a0eac017ccd70492439417d4029805204ac051802f013200840758bb51f6e1dac5b08d6e81d703ac014c0a3005e026401083a707f20f2404685531f16028c01780990042009c09d81230051050627c8469028104ae051802f013200841d383f9026a009c1e4808d0b0e048c09d812b1b12062448f8f8b0f3a15643bb83771af2006e538801a831333d469782d706da0d847038a711bbd04ae1d383f9079202342a98f8b005336143aa8028805f00bc09587e9031104ae01780a30066009c2c3812b031200dc0228db5047e365a022c0430a9a01120c4c02f185d04ae01780a3004203ac08ec3ab1b5a093c6cb80ad0272336a075c0271b6900be01383c9011a154c1d4802f01d60fe408e8f8b0915047601780eb07f20ea42a98027079202346158455096e25a47c7876b0c9e051c7db8b7f0b622dea075c0a3004202dc0758139175d03ae0518021016e04ac07583a9175e2e24056811c8257028c01080b7014600845d9836d03f503ae0518021004e122a017c0a30066009c021802f08d20fe409585b106f215340f08f271db638d408380eb21be100c0f5842a825711a41d48553079202342c38045025611544b487850ed61dec0a383771b2904ae119820c805f028c01983a9004e0f24010802f0b620de42a68f2701ee041c0758019025612ec12281891b22049c683418986c202b42078cd5099e2aaa095cda91b26335c1b083fd024e0454686402f8146008401980430752) (ReplayFast.packedGroup 6 0x1c41af893b08d20074005836d029e024c2d68c6280e300740058cdd003a002c05d8071003e3a84091801d00160e9c791876b0ee21ddc38580a7015902ee0498c30813b11a400f801d0016053c17185af079a132402b8d1280e311a400e800b074e04cc62183cd099202ea022c10f008900d600e800b1b5e00d4038806a811302745be4071803e0074005824f0b5a020c00e800b19ba022409f8070811304f4127801d00162fd460a8c43009e04fc61b8127180e04046104035803a002c6d78063013a007c09f801d0016093c2d68035010601c600e800b07fa05240ea4063803e397c0554035803a002c66e401f803a002c6e08071003e0074005803500e602241af836f06da2b445e68bcf096e16c45d3806281130224039405982460162044c135003a002c09d812319ba007400580a7021900d600e800b024604d4049808906be0d845688d1f1bb6338c01a8de08113024c09a812302760222056c03b003a002c6e4882b1a2d022600e800b19ba007400580730112029e16b8d12811300740058dc91a2e35dc1e182b480e304f400f405999ba351c68980f9017a032402c807080d700740058bb680b717542af828a803f02ac04e801d00163704005801d0156016c00f80db00b602ac00f810280b7002c00e8dc1003e02ac035836d00e6016c1e581cb06ea438c0098089099224ec1f180a680d702ac8718105003f02ac04e801d001604e46e080ab003e093c325801d001602b40358aa106f219dc4e5826b1b7901ae00e800b1b6d007e00f801d0016370200fc0ab003e0074005806b019e040c06dc0db022d02a608380a8822f0eac00e800b011a36646d783c307f23aec3b587711c820484689845703aa3ed423b4103803a002c06d8104819f02ac08180ab013a007c055806b0796045c1af835506da004c1f383e3019e029e00e800b00ea36bc6de815f014d045e00f80ab00d6040c082c01d001633746d79057041235c2081d0e30139033e00f80ab00d60224039406b803a002c067806b01b70d846cc406b8766036c22d806b0561036e0678139003a002c6db80ad875600740058d99015a3372067c24f013902ee00e800b18ae0d8402783c317ea00ec394876b0ee21ddc3858fcf081a3f345608c06815700740058c3080d704fc4e5401f803e133c26484d300d6002c00e803700e602ac705823f1bd102ae1fc801d001602ac75d8d988157007400587711c820a9400c406b803a002c62b8c6718ba31a4621864f00d5007e264800b003a134c267801f003a134c1f285b3204a14ec0f5401f803e027600e800b016e2eda044c01d001602346db80db19b901ce00e800b1b5d018e00e800b011a2f1c5e88bd5179a0eb41fc864f1781007e5be836f18ae2df46338c5d18d20fe4018802e803b169c00f85ab026a018c09d813d080636b400e8073099219fc14a8edf003101ce031801f026a048c0448bb51b6a336c0398d108113018c00f8135024604f46d68093015636d2031c5a9011211a400f85ab013a04d4201806307f2050204ec13b003d024e01f812b02e63eb2044c063003e16ac09a813b027a100c33f89db04360a5403a8a2280c7007c09a813d0806024c1e783b70276048c03285ab0cfe0064086829500ea018c5408089097a163a044c6eb1a15019683f809d0185018e09a813d080616ac09d867f02fe026400c829500ea02ec380873100c612f411d8adb0f4205cc0ba816b0ede26ec54789d304263c740a3844903a62b9443d89ea80c72ebc2d4820103762b92017c64f04c5009e201801900ea408a00fc01f016e30bc2d4801f06de009c6168c291c4213a41fc87730ee21b843c785ab0032186c22880690a65009e6168e210ee612c460c85571c8a009609f8a06803f007c0128bb5003e009c012806480530ecc0674025805e00a40828089006e0f3c01284c90b56018a044c3ab079e3b742d589f9079e3b741af85a91b76365c6a2819f1e3e02243b581030eee0ddc6da41058052438c1278fa706ea100c67884f9020a1cec5514029805e045c2d4824909f2047486383cf04d21dac3b887771c82056426485ab0032063c1e1804f069e10347e68193005236ac23a8d0e8053083c00c802904d6193c6b441939a7e11d467d418f9a7636546c8820f0c9e09aa0acd0c704d21dac3bb815906ee36a46a0818587f213b20acc2690ed60eac6c98d91078e11547bd8d64823b431c04485ab0206431c1e78edd06be09a40c290c706be09a43ba86f9006e34ec1078802822f00bc871824f1f4e0dd427c90c7022e0db46a1819309d9045e2018075154500be0178c2e82070ecc22d80c705b100be2d48c09005e30b40148c18803f007c5da801f004e01965cd82090aae00dc2d482eb1ee22eca00fc01f004d018e01b8d971b5a00641e1804f06c20fe40f284bd0ed607bc3bb855b1a2100966cb8dad047e36d200fc3cf00c6007c012806506da16a433a406580ca04dc4b881d507f236b2032ccf1201e1dac713877700ca132401b83ab1b2e35bc6d68cdb0786013c1a79057081a3f3468880bd08ae07c43fc4065806e01946da823f0205009602190e31f4e016c2019049004a04161b68dba804b04ac08280f71d0610348718cf1205a40941ba8933201e3be43b88e1d0f1e36b466d818f138636d200fc469099e093c1d985ab0026019416c845b1212)))) (q (q (ReplayFast.packedGroup 6 0x142029cad1027a100c029806700220eb4049855303d6048c044811703260f140478f8a81130f041b089311f1606cc0d2818e80a7019c09e8011012605dc0a78119024604ec1e081e90256023c044405189d205fa003c7a3028d001620783bf06c20fe425b8455074e1dac3b887770f0e1e3c72088eb069a07b424b844b057211bc002800700a2014c18586310bbe0a644c683eb0eae135c2dd400188aa00040c141f3841204720f8cef50ff1002e0058c8a831b002c0c64111801604420e7c00b039d07ae0058c7083d3002c63e41e5801632b20e9c00b1939072e0058c968387002c5c041bb801632520dac00b18e906ce0058c728353002c635419f801631b20ccc00b195d06560058c788327002c63d418f801631fa0bfc00b193505de0058ca482eb002c6534173801632020b5c00b1631057e0058bd682b3002c65b4153801631da0a7c00b18dd05360058cbe8293002c64f41418016323a099c00b197104ae0058ca2823b002c6444119801632c208bc00b1951043e0058c98820b002c65d4103801632f2077c00b1925036e0058caa81ab002c66040cf801632ca064c00b190502d60058c868147002c58f408d80162c72041c00b162d01ee03d89a5144e110450d407b80f6268c21a8a2080f710a421389a880c7272c5ae404f899e2bb2013c3d11db900460058baf192e36740088dad0b5a36ac1b6804f207e16bc81e8026809f0dd4025c00b192e00446d685ad0b0e425480f90a91b22367473583d10b5e38c400c8d751b5208dc57840118016325c80f822300220de41ba8dab016a3642008c00b192e004481f803f008601d461484ed1a7d0116207877d11d500d61f28ab0803b0074061400b8146002c022802101910076159801d0951007e2e88463003a0354254401d88c618fc061400b803e00d4025800b0b5a00740918d24803b012c005801d003e16b41d38035026a33a41e48457017a35ec481813b1b11007e00f8082803b007c005804f003a37e2027c01d0096002c2d68dfc809703241e48035001604ec6c081231ace08a4684401f8096007c01a8135009e0f0c00e800b011a0d8c03180cf024604ec69382d71b95018e1b180631e61007e025801d006a002c09a801f1bae33842a984e9050a195409d8dc6803f00d4049801f006a04d400584e906e2334c105813b1b01012e064804b006a04d401a800b1cbe04ec03d8d3c806b011401a408988aa0e9c2a98088816b07a418740899ece05b2031c46b0ef1011604483ab003a002c0228da501b634240318d9f029a11648718d8f1ace08940a981f680c7002c00e8da5008a018c1da90e31276363c2d6835f1b42141405a8d6681b704840224063803a002c6d280450016368c871800b1b1e018c09b800b010e036c6d08553006e36042d8899b0031018e0058d8f01b602a46d04045808a018a067c00b003a33aa05bc4551d99011605b801f019201141bc85b1019e0eac060800b1b4600642a980e91b02049468487f51b3e2a846ce8075216a05da022c0cf003a002c0418da309d2036c6c7824f008a367404387fa81b703bc7f440cf803a002c1da80cf1b3a16b46d081030b5e24ec00c80db1b3d040e005835f06ea3c7412d8d8e81b7368422a84b90362070c1b18d3d008a363a067c24f099e16b409f80db024e033a06dc3b5003a002c05183cd08b62a8459b823104a20d7c15881af0b020b2444540cf8016363c005804f1b42367c6848f311ec63cda064c01d0016369205dc363036102b61b782c2805b39c401640ab88b2090a053c3af0116412c7db409d875e3e42043c20f1a79020e0058da0803b020c00e90e3010e022600581f28107020c04383ab006e02240058d091b1e359c1e1809d1b3a115c151409d82720072044c1210039021e00e81350069020e00585a71b4501ce31c84c080d70ea45d78b9b17662e3c0868557040e0abc27484570caa01aa038c2bd045101ae08c87cd0ae101661d38e0e805f30bc7108c2c803b169c025800b19a6007405b85a9005e002c02c806b09d2309c09185ab1a12006422b864f036901ae1ff83a918962b4409185ab06be348c6fd8f1d08ae193c7e140598016309c09e8d9c805f018c017800b1b3d00be02c801d001616a403583ff0b5600c46d0801906e200ba02cc01d016e016200ec06300e20074039800b1b1d01ce0058da3001601cc6ce85a90b56368400c836309d209cc327808280e70f3c0058edd06be01cc45d8d66810732d414240738b523682038c063003a00d42d48059001601ac6d08d8f06c6048c09d81991a1101ae0058d9c80c7002c6694059827a00d2019c5570065012e0058da280370ecc00d40358016309a00ec01f003a002c6d1824f00163e9c6698da11b3a13a485a87fa803b007400fc00b175900760058093184d002e00f80b7003a002c0358063006a007c7db8775010e1dc4385876b07f200c41b7804b003a002c0468059186100d600f80b7006901ae09a8c30806b01cc09e80aa803f007401a8135001602240358071006a438c00f81210b5a020a038c071006901ae03580348107007c00e800b01060b8c6894071803a002c09c8dae80d704d40554035806a01ac038836d003e16b400e800b1b7901c61fc8071006e0ebc00e800b06821dc47208cdd075e007c1da801d001602747e28375127636da038c01f076a) (q (ReplayFast.packedGroup 6 0x1ae093819480a70034029815f029201ac22a83c500e2156408e4071814e06ea035c00b021d014e001814900a2074a006c00d038500b639f80cd1c210036006812100a500365cd802d176a025c0068091075e01ac01b809f0dee1bbc39e8e27021a01c45c74097826e014a048c097175d014e04b800d00d6002c01683ab00a62f2c5e28ba5171a11547c9822b0dde12e47ac8bd30b562f42029c097012202642d4805281332e2400683ab00d6002c7c986f51c8202645d08fc5173902660068b8900d63e4c37a8e4120ae0d7c37780910756022c2ab85b1013225a4144898d177e14345ea40919712024404b800d00d62e7c5f28ba281232e2400680370756025c0358557013e1bbc3798e270ede02445d580610fc23eec0a580a509d21fec5d740a597863f1c5c84091801a0eac04b808b00163fa40488bc2812f025c09c8b88812f025c04c8127001a01ac0168bb520e22edc5c783b1034102660058bb0812f0034035802d176a2eb42d482751765001e003891e812326345e4406f88aa062a01ac03521c1016622a83c50aa60ec4045803700b242141c386f90ed6027c2b3834680d72e6c01682091769007e26285b1003d01a651688ad03cd016e15582ba801b00345b94049878a02da01cc09507a2030a016c1c307a200b401c80d9209d00e65d88039175e00b40e18aff160600345b981510fc22eac0a78bac8073049c016c02d007204fc5d74039807216b443540398b5e00640058bb109722e3c22b800d16e600dc0c08bac805b2e3c5cd81c307a200345b9810d01e6002601b83ab013e07e437b86ef04461cf47138008801b2e6c02d800d176a397c5c9809b048e00e45d780cb005900e60068bb50386397c5c9809b07a2050c0988b89171e2e6c05e82af020205ec0ff80491c9e02bc111814b022607d2006c13d00b600345d781c31e3a1dc4720813b021a05b416b8bb1025e2e3a006c1c306be003485280fe801b070c1ee813b001a393c05782230072016e09a8b8880732e6c2ab810d040e052c052802d82462e3a006c1c302760edc0068061014207f45cd8557175616a45d984e906c600b45c4803b0db500b6094814300d5005e1fc81a680170574016800302be002c0dd803905c6005c0ca8121033d00e61b68020802f002c234815d022206ec016800302be0ebc1da84c9079a3c8c1718771032a1e3c2d78fcd002e0064206817f0c3612f4225402d801611a40ae81d3007206540dd8111005a057c568813500a20d7c0cf81490fbe16ac177402d89da05cc02d819f005a070c037836d06c201a40bf406f99be415c3ef89cb097a03f202dc4ed02e6016c0f981d480b70db41b7817f0152070a01cc15d03760574091815f0242067c00581d300b6415c1ff84ed02e600e40bf836f06c2070c034c54d01dd016e0ae812300af07cc0af403982ba048c0af81d303e609d200bc4c908ca0f340aa84af012e0f9c06385b106e6015a005c01702ba003c00b815d001600e409f806300b6052201cc15d0072074a005c00b02ba16c40bf405b8b56002a01cc5af0015005e0ae81ca801705740e5815d0016003e09e815e8017002c03780390132131c0ae81f3027e069410f88a31122003c44a81b71162120c44d8017073e223415f810c802f2254451848702f2202c21d84bf0f6a1e4c208889f094e016c45a400f827e003c00b815d02d205c481b880b123601f443180690385016e354807280170ecc49d83b3098e00dc1af83cd08b6030c2a8806f02ba04fc0058182803f0ecc1e6845b003a007c02d809103263ba2037c03902ba074a01cc15d023a01bc0ae803880df04fc1e683b30b0e06cc07d82e9035201bc15b8155206d06a600c8205024e06cc0d482af039a0ecc1e6845b02d240dc1888014839b116c26383cd166e07345058a090d5e06bc50741cd87660f3422d8292835308140ae81e902ba04e45508241035106ce09f84c702ba025c00c810d034a065410282af112223fc0d9879b11e906ce357892d1219069643b874d206d064e13d869481230f3455085b306e602420c7c29d0521057632683db03263ff40b18eeb1fa240640ae845d031e08ba0c9cf8d09960574256868f031e406402f822e831f16ac326418d80320524343810e831712dc0c04029812a00a42cb8f2501d5017613f805d05a9060e85e82b0825f0edc1e8812e801340cc004414f800a3aea0a3c3d1028e12dc0dd414787a20f340874103800601440814025827a051c0128c2e828f04fc4b8411f9b2e34446d18bb5023e3702095c3bf078a366206bd061012a00642d9859b0b2e030c11c835d06f6035c2de85c916a22d345a28b4116aa13d4274840f09762b9a065c0bd00760ffc7ed8f45019501161df804480db0c6c03641198f161eaa04dc13b0219012e030804a811336bc6c88d3f1b56440c5d7405380222f1a025d0a306b900e62d381488007169c0a480031cbe05ca001c11d0ab2000c80e81c3027604340918195013600862d6817e8007085c10a813502e6043408e819f0006070c0498123027a012c0ca82af03e23d22001c21502e604d40cf8039023a05ec10b818d03fa02642d681bb004205fc1fd80f9039a062c0014051824606540298051026a070c0cf81bb005b00b4070405381320082028c067027a004409a8051203a07f40cf85531d45014609a805306f2) (ReplayFast.packedGroup 6 0x35a409b802880a7014c2d780190016029c1da806d0062019c041837b1776169c0378da5014a363c1568da0810716b4029c1390062014c6c78d9d1b460efc22a80831acd014e09c83ab00620dbc02983bf032e29d46d687790242342c22c8ed71ad1014e0378d90806b01341d5808b0062019c1df840f097600d408f80ab1e2a2ba44f68ae716ae15542f683f70f7d00a6004810c8043014c0448029004101460058d9e8053022401480671b3e2a84028837b0b5a368a028c0890052367c55080670ac2023a014c02901120142047c0eb003e0dea028c00b024e3432014c0890052002c028408980a602246c880991b1e049c2d485ad1a0e04ac6cc8d97011e11642a983a92096038204cc08900a63644267806700a602246c883b302010226018806706ca01341df808907fa03e4207816101323c5425a8019074a0a84063408980a6367404480190183019c2d880dc81130224029806706f6009c6ce40b39aea21bc05940898112014c6138d9d0b5216b46d28da301d20ba2044c053011204f4060409986ca0ff404c40c186ca03046ce807501f2058425d80c4811302241db836500ce0ff407c816106f612d406340899b420efc029806701f6022403383b70b66134c080c37b018d022672f813d011103ee2d3812300ce03746d68d0b1ad20ea4710845904ad03761bd802680a7014c78e876b1c4e002c053801301ba04046868b4d1f8e0b5c66f814b021a0cb419880fb0195040678e80dd0ee239041d381b11f8a00642d78101021a0ccc66f8d0882033c743b88e4102da0b5c68840dd8246002c06e8c2b20ae049408682051ad5037609181b1003216bc06e8c2f047a049408640dd836200642d783a707fe3c743b88e4108aa11dc7e2876b0116415c6d183491b1d016e11c80028097029c06e80fe8007012c001400f801e016a06bc0d7000503fe16a8002807300e40014027804e000a00fc00f003d03f611b800280cb003c03240df801e037a00ac00f0029039600780e481c7003c07140fb8efe000a079cfbb0005037606e800281df003c0d740db801e197a06cc15b000503561eb800281a71cfc00140cfa14a000a066d05b0005032e78c80028193418400140c79fae000a061c00f01a502c60588002817b25ec00140b99c9e000a05bc00f018502d600780b880ab015400140b38166000a057c0af000502b670880028153055c00140a787a2000a030c061000501ce2468072808b116402240578006015c11b40a5838e000a051c0a3000500b6001800f07a200b2051c5c103820b5202ec05d0005017e001805f03723842036c00f0006075c03680b2813f000c72c8e10812f074404b86ab0d4a1ac454e4097812e1aa43578afa812f2a643508a9a812b136c001401d8006003c1e884c508b60072049c00f0d3618fc08d40918fc2000a046cf25000500d63438369081e00d2041c3b1054501c68638e011ab5018e4b88a07185d015e0b18ee880a70dbc1b28d8e80530ff4056401b8042014c00180290006003c00d81d880a7014c0284009800608140044053800600dc1d580531c22088c09f8d851a1a07e46b5405380060f7476e85a920c1014609e8c2a8043002c6d4400f812a000e02885ad00a2169c02b80510b4e01c4033806300160144001815f001e05fc2d7801903760fe475d87710f1e0624087400f801e0084028400f801e05242d38050801f003c04190e300a5020e2c3805780ae0142029c00b00a60144001815f02ea05dc048811680a7161c28d80510006057c0078053021603ba028c051039601c609c800e80b30dd40064051801e014409a815e80a3074c028807100b2074c028904500e306ec038800b030a032405a816b0106053a038d0e3001d01460e981f3001e014482290e30152073c13980ce80a3074c0f9805103a601660f9800d006e0ebc04f86f30ede3eda028c00b08d2003c87180a904ea01c2007c00b001e057c0018059011a06d402885a902a5023602c800f02be000c05383a7037600ec0468fc500de1e741b78361001a16a404980a30149023608185a9029901660dd80a7001e057c001817f021e001c0e9400f814e06ec007800d1f6e1dc472083a700b23f140874059801e05bc006400f814e06ec00781eb00b200dc0bf808d021d016604b836101de043c7d3814900b216b40e940a7801e072a052c3a708aa03540cc83bf1ef60502035c35f00d5028e02881e480d712d40a383e680af000c029815e801f003c05181d30752002c087819f00ae01ac0a485a902fe029c00680a5049e16ac3b880ef003206ec3c783fd0311029e0bf837104e501ae05181d30752067c005810f00ae154c0d0806a80af074c09e8056814b093c0dd872901dd028e051800302be169c02940a38b5a05fc2d3824f033e000c0af83ab001606ec087814901de097c1ac4099897606f204bc03700de043a048c36d006e01ba046c36d00dd01c60828159014602340a780da80c70044099405380c6014c03883cb0b5a02442d783b50016133c76e810f037600640c681270976186c10188410c5a27cc0d5407180a60034005810f01de06ec53a87790dae03bc00681bb06d20eac7918139033d014e02981ca80c70034029814900e2025c12681d3027e018a04bc1cb012313940bf4071801a002c029814901de09340e9808b0aa60ec408781bb0156))) (q (q (ReplayFast.packedGroup 6 0xd4057814b00a233b401c8d2880a3029c01a80af029601446d083b519a6002c01c8d210176346201cc71b00d61e92015c009000e002c053802b0072005401a80af01e6052c02985ad1b4213ac2d3805519a618946844055802237c2029cdf51bde33a469284b90f4900e60058d551aae332425c8025014e02bc079814b0f4a33f2015c00703b6368a004c009002a029c01a80670082011406980290b4e3b8a012c015006900266d18007800e009400480631b4100260038561004a0024274802b00a6158401c4053808e309c009802d002a1fec02b8b2501b100ae27480070ac2011c613802d002a01941af819c804b00240038561014e005401a80af01e6342411a814b0c4a334c09a8065184e0d7c043819c800f00241fc8015004a00ac029800715d63df2029c0a7002a00d4057814b01e6002c6158d0d1a8204d4277862519ad00ae012800907f2002c01584ed1a8100ae012801500120fe42768006804b1584023802500aa0054028804300ae00d4033800907f2007c201805303aa0d7c0154055802a015c2b0804700262c2c06c803880a7029c05780a901e6034c2b0801300be0cac06585bd0b92172c30884f5017e02d450f8a1b00f6288427480f708622c9c08a8b2e803f0fe4032835f03a9001e0538035015e002425b83f90026001c0008d43003e0036026800d02ce0182006c05500a602f2004c0150ac200341af800900ba00b40ea405d8ac2011c614400980ea04d4614803501e601740048d0a80bb00446d74009814e00341af804d00ea1584009802d00122ce406c805700b9002601b855700123dc409b8dcc801b019403a8065014e00d40578cd500e2010c0b3800c80e3029c01a80af029603cc00880671b5e088c1d485610036011c01680711efa1dcc7808d030fc63072038ccff0fc63032032c041008a003202ec0150ac20d7c0268071033900e6053805d002a00d4033804300ae030c07980d301fe3b8c140802b0052038c0228165017e3e241f08038803b376c6f8840f1bfd005e09f8017004e018c001c047043e029c00580c9015a034c07f8ee302fa000c1328043005201940d180451ead000e05680a701fe0714057805d0006441c00e4017814e0ecc00585ab002e16a401384cf04ca032403380d7015d020e00a802e80af010c02b40818b3e024a02bc05b00ad01fe771807782ce00a2031c01500a1011e00a804680af015c0144047826a029c01a80af076e00fc050813b0436014403f80d300ce048c0b380291dc602d42cb8165016d00b601281fd1c46005401f4025804a00dc1d58063159600b41048d67002a01446b684e906da0d0c3b88e41008e04fc1048ccd1392002c03b8d6a808f04dc031402d9b46018c56581fd01020054053803500ce014402180ff01a601740348065050206e40df802d01a2011c07980be8103018c09f8dad0102002c6da4081804a0084009803715960364037835f06de010c02d800c8043181c57e814f004100960318acb004a020462a8c270106002c62d8455096e04dc0d68be681070dbc1b6805118c102060128acb001600546148c2b00a230b40038c2680ff09c407680e701ca00a40c880de80fb00e402585970b6501e61f290e080d309bc136822e80a3010c028804d0055019e05380350171019677180a2805f016404a400d805e0032015c02b001900a6014800c80c30214006405b8212003202bc1df001901560f1800c80a70774006405183c20032027c079001901361bc800c808b041c006403f807e0032020c0410019010e021800c806b015400640339cc601a2000c361000100c629c809e805f015403f402b80aa0202014c05500f900860668b66803f03345994003814e000a00ec061014e007a00bc08d0b2e008200ac017003a024405385a700b6005c00e8029076a029c2d780190b5a024403080d30096036c00a826f0aee18b40b48096805300741da80170b5a0f9404a401d803a005c0468597002e0074010c08d01220184053859b003f03541ae83e10472036a00ec017019e0f8400b8091014e000c11c805d01b63e24005841a802f007c09a801d002e3094614800b1856065c613401d803e005c05383b302860304014802b004230ac00e84c508b6015c2d68145031d008600b801f028600ac6188c2701820064612804d06ca008434384bb008a03d2015c5a90053005c00f814300ce00a42d3802f0ed61ddc6128c2701d629d46154029814e019c00b801f028630b46128365076630c40528505025a2ff40a28c19021a0194157837b14f9007e00b802100ce33445f383b719a600c466a801f19b20dec01480c7099a006200fc5a900423344669803119aa16c400c8cdd0056335c2d6801e805700846688cd30062335400b8be7005611640988cc28063065c0058cd68053008400b8be719a20d94018802919ba33342d38cdb09d200cc04d4029a202440c66d8e5f198d005e010801719a2002c66b802919aa065c66940298042005c01485a719ba029c00585af0166006466b8cd119a603f4207804e8053008400b800b19ae33441b28067014e334c07e8027099e049c1bd8cc30b6216a429c854b0a7e00640598034802f002c09c80291b2636a400b8051001636d46d4836507f2075409b89ca802f002c0908d0d08ae0d9401885af0032005c6cf40298272014c0908d0b014e) (ReplayFast.packedGroup 5 0x16ac1d98035009a02c403e8453005a049c234801b014e02bc0a580d3001602041af84cf0026368400680111a8612ec06c803305362812001c001004e0054002804d027e000c003835f005a00246a180191a8600f463090d518c500660ce81d509de3042008cb2720b22c3a001c04d000500260038001004e00540268005027e029c01a80590062002c07e80d300ce133c004400f86be409c110800f145228947338423085e28d450f9041134d00261af80691dc6087c001902700460024007c4e9135e13ac82c8cca8013280c512862b0846287a003c0050002009c00a804d0b661a7409f803500b200c4053800b01fa034c1d980670102133c0938da1008e00b40078ee3043e000c8138d59004628dc5068073144900160538015006a034c03385a71dc6029c00a8035015e00140218076800b00040138015006a016401884cf0b4e029c07f828100ce06fc00385af009a01a431683b301a6049c007800b010200240028097027e36340e4813904a500366d08cf918ca3a546994009800200542d38025027e0862003c013014e19c42bb857b01e203ba002c0a7006a05a405740018016029c0048005076a16bc0368015006a16b405780f3005e052c07e85a7004a0004003800d002243dc61f825d18b2319403c806480230fe400880191a5a377425e836103dd00461fc84b7146634746f3809d1eda0122006ce091bca28cc63140078022380a000c005002a002c01a80f30b5a029c1da85af005e169c01280fd015e052c004836d000200446ff8d2b18ae38146ed801d08b212ec1df8e950c36126467987a90f56010402286d70f1600a4807844f1cae0fd455787b8800300241b68005002a002c01a80f30b5a0ed42d7802f0b4e00940338223003212f4003800d07f2007c01d8bef00022fa200fc06f051e0602006c4bd07f20db401b900f03de1dcc3d7806f0302346c6988381070a3a6a003c009000a16bc00a8035076a16b401785a7004a006425e836d00820114014805f0096114c00380370301001e00c8c2507f2029c01a80af0296002c615818702320622002c0470012001c0058013014e003462a80151626316c5888b15074e00d425b80d3015e03cc0a58c050f4a2fcc020804500ca00a4026805900be318462080cb000a015c7908c12801b001c6d68009000e002c00980a7002a00d40578021001a00d40798007001600b40158d2f154e007a015c3f9006e066c0ea84b706da381a010c02116dd007e00f8cc4804b029c01a80af01a6019c01f807e8013001c0048def0b4e005402a4009800e368c004802501e500261da80090b5a020a004c02b001200542d783b5014e)) (q (ReplayFast.packedGroup 3 0x52c06983b30016019c0408027009a0d7c267812708d2004c00180b10b56006c03e802d08a6001c004800f001a004425d80d900b6015c014821d1e7e00ca004c005002a019c0168001024e11a400d813d014e002c013805901fa00d406983b3010201342678017204e08746ac80091451003e0008005002e005400080a7027a009c0268005005a002c02c80fd099e04fc0074007800a00540338001027a000c016812708d2006c2d58027006a016401880a7001603f406983b3010201342678043009e409c10e80070046002423e84bb1ab10026512848d146d001e0008015027a019c0018005008608740139027009e) (ReplayFast.packedGroup 0 0x204e40008015027a00140538035015e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25840 : (runProg 6 (evenMask 217) (s25840,get4 s25840 0) p25840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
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
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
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
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h78 h80 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s25840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1101,Z5431,Z1101,Z1101⟩,⟨(R (R Z2164 u98 98) u108 108),Z6927,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),Z7837,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z190 u72 72),Z4302,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1391 91),Z5678,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u78 Z2371 78),(R (R Z7083 u24 24) u88 88),(R u78 Z2371 78),(R u78 Z2371 78)⟩,Z3209⟩,⟨⟨(R Z590 u16 16),Z4488,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1564 27),(R (R Z5982 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,(R (R (R Z7320 u24 24) u85 85) u88 88),Z2594,Z2594⟩,Z3394⟩,⟨⟨Z885,Z4672,Z885,Z885⟩,⟨(R u37 Z1879 37),(R (R Z6736 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2794 120),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),Z5478,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2222,(R Z6969 u85 85),Z2222,Z2222⟩,Z3076⟩,⟨⟨(R Z296 u72 72),Z4340,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1424 91),Z5754,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R (R Z7117 u24 24) u88 88),Z2415,Z2415⟩,Z3267⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4532,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6186 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2651,(R Z7378 u108 108),Z2651,Z2651⟩,Z3447⟩,⟨⟨Z929,Z4732,Z929,Z929⟩,⟨(R u101 Z1903 101),(R Z6813 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,(R (R (R Z7669 u24 24) u88 88) u108 108),Z2850,Z2850⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4206,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5536,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2239,Z7006,Z2239,Z2239⟩,(R u121 Z3143 121)⟩,⟨⟨Z459,Z4384,Z459,Z459⟩,⟨Z1502,Z5780,Z1502,Z1502⟩,⟨(R (R Z2460 u16 16) u40 40),Z7170,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u78 Z714 78),Z4580,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z6460 u24 24) u88 88),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u120 Z2686 120),(R (R Z7507 u24 24) u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3536⟩,⟨⟨(R u91 Z977 91),Z5039,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),(R Z6865 u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2932 121),(R (R Z7685 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1365 27),Z5575,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2313 101),Z7031,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3193⟩,⟨⟨(R u27 Z522 27),Z4428,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1537,Z5804,Z1537,Z1537⟩,⟨Z2541,(R Z7258 u108 108),Z2541,Z2541⟩,Z3326⟩,⟨⟨Z765,Z4624,Z765,Z765⟩,⟨(R u34 Z1820 34),(R (R Z6491 u24 24) u88 88),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2753,Z7565,Z2753,Z2753⟩,Z3615⟩,⟨⟨Z1031,Z5381,Z1031,Z1031⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6900,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u57 Z2948 57),Z7789,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5443,Z1105,Z1105⟩,⟨(R Z2168 u98 98),(R (R Z6947 u24 24) u88 88),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7844,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z194,Z4312,Z194,Z194⟩,⟨(R u27 Z1396 27),Z5716,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2385,(R (R (R Z7095 u24 24) u85 85) u88 88),Z2385,Z2385⟩,Z3233⟩,⟨⟨(R u80 Z608 80),Z4502,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1571 27),(R (R Z6054 u24 24) u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2618,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2618,Z2618⟩,Z3415⟩,⟨⟨Z901,Z4686,Z901,Z901⟩,⟨(R u101 Z1889 101),(R (R Z6752 u24 24) u88 88),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2819,(R (R Z7640 u24 24) u88 88),Z2819,Z2819⟩,Z3666⟩⟩,⟨⟨⟨Z35,Z4100,Z35,Z35⟩,⟨Z1193,Z5488,Z1193,Z1193⟩,⟨Z2227,(R (R Z6976 u24 24) u88 88),Z2227,Z2227⟩,(R Z3101 u108 108)⟩,⟨⟨(R u8 Z309 8),Z4348,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1428 91),Z5760,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,Z7140,Z2429,Z2429⟩,Z3274⟩,⟨⟨(R u78 Z702 78),Z4546,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6246 u24 24) u88 88),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2661,(R Z7382 u108 108),Z2661,Z2661⟩,Z3491⟩,⟨⟨Z933,Z4963,Z933,Z933⟩,⟨(R u37 (R u34 Z1911 34) 37),(R (R Z6818 u24 24) u88 88),(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z7673 u24 24) u88 88),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z3752⟩⟩,⟨⟨⟨Z88,Z4220,Z88,Z88⟩,⟨Z1329,Z5545,Z1329,Z1329⟩,⟨Z2243,(R Z7017 u108 108),Z2243,Z2243⟩,Z3155⟩,⟨⟨Z483,Z4394,Z483,Z483⟩,⟨Z1509,Z5788,Z1509,Z1509⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z7208 u108 108),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u78 Z722 78),Z4592,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1765,(R (R Z6472 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u120 Z2691 120),(R (R Z7511 u24 24) u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3568⟩,⟨⟨Z985,Z5272,Z985,Z985⟩,⟨(R u37 Z1974 37),Z6874,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2936 121),Z7703,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3813⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4264,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u27 Z1377 27),Z5580,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,Z7036,Z2329,Z2329⟩,Z3197⟩,⟨⟨(R u91 Z546 91),Z4444,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1541,Z5818,Z1541,Z1541⟩,⟨(R u34 Z2553 34),(R Z7275 u108 108),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3341⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4638,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1827,(R Z6629 u108 108),Z1827,Z1827⟩,⟨(R Z2774 u56 56),(R (R (R Z7572 u24 24) u85 85) u88 88),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3620⟩,⟨⟨(R Z1038 u88 88),Z5387,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u57 Z2067 57),Z6908,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),Z7794,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z5457,Z1115,Z1115⟩,⟨Z2193,Z6955,Z2193,Z2193⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4322,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1400 27),Z5735,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2390,(R (R Z7107 u24 24) u88 88),Z2390,Z2390⟩,Z3257⟩,⟨⟨Z634,Z4512,Z634,Z634⟩,⟨(R u91 Z1586 91),Z6089,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,(R (R Z7340 u24 24) u88 88),Z2641,Z2641⟩,Z3433⟩,⟨⟨Z910,Z4700,Z910,Z910⟩,⟨(R u101 Z1894 101),Z6775,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2830 u56 56),(R (R Z7654 u24 24) u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4120,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5493,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2231,(R (R Z6980 u24 24) u88 88),Z2231,Z2231⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z349 u72 72),Z4362,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1469,Z5767,Z1469,Z1469⟩,⟨Z2433,(R Z7153 u108 108),Z2433,Z2433⟩,Z3283⟩,⟨⟨(R u78 Z706 78),Z4553,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u80 Z1644 80),(R (R Z6354 u24 24) u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2670 u56 56),Z7390,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3510⟩,⟨⟨(R u27 Z941 27),Z5018,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1915 37),(R (R Z6824 u24 24) u88 88),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z7677 u24 24) u88 88),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4228,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1351,Z5550,Z1351,Z1351⟩,⟨Z2249,Z7022,Z2249,Z2249⟩,Z3173⟩,⟨⟨(R u78 Z497 78),Z4402,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1518,Z5794,Z1518,Z1518⟩,⟨(R u80 Z2477 80),(R (R Z7229 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u80 Z752 80),Z4600,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1788 u33 33),(R (R Z6480 u24 24) u88 88),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2700,Z7536,Z2700,Z2700⟩,Z3574⟩,⟨⟨(R Z1011 u24 24),Z5278,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6881,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2940 121),(R Z7776 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3820⟩⟩,⟨⟨⟨Z165,Z4276,Z165,Z165⟩,⟨(R u91 Z1381 91),Z5608,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u14 14),Z7047,(R Z2351 u14 14),(R Z2351 u14 14)⟩,Z3201⟩,⟨⟨(R u91 Z555 91),Z4464,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u78 Z1545 78),Z5831,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2563,Z7280,Z2563,Z2563⟩,Z3373⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4650,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u34 Z1834 34),Z6714,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2778,(R (R (R Z7576 u24 24) u85 85) u88 88),Z2778,Z2778⟩,Z3637⟩,⟨⟨Z1047,Z5397,Z1047,Z1047⟩,⟨(R u121 Z2106 121),Z6913,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),(R Z7821 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5472,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R (R (R Z6959 u24 24) u85 85) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3052⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨(R u27 Z1404 27),Z5750,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,(R (R Z7113 u24 24) u88 88),Z2404,Z2404⟩,Z3262⟩,⟨⟨(R Z643 u14 14),Z4524,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1596 91),Z6115,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R Z7363 u108 108),Z2646,Z2646⟩,Z3439⟩,⟨⟨Z921,Z4724,Z921,Z921⟩,⟨(R u101 Z1898 101),Z6800,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2837 120),(R (R Z7658 u24 24) u88 88),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5511,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2235,(R Z7002 u108 108),Z2235,Z2235⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4372,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1498 u85 85),Z5773,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2438,Z7161,Z2438,Z2438⟩,Z3294⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4564,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6428 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2679 120),(R (R Z7501 u24 24) u88 88),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3519⟩,⟨⟨(R u91 Z967 91),Z5026,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),(R (R Z6828 u24 24) u88 88),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2918 57),(R (R Z7681 u24 24) u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4244,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,Z5566,Z1357,Z1357⟩,⟨(R u37 Z2291 37),Z7027,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3186⟩,⟨⟨Z505,Z4414,Z505,Z505⟩,⟨Z1533,Z5799,Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R (R Z7234 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3321⟩,⟨⟨(R u80 Z757 80),Z4614,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1814,(R (R Z6486 u24 24) u88 88),Z1814,Z1814⟩,⟨(R u37 Z2716 37),(R Z7549 u108 108),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3589⟩,⟨⟨(R Z1015 u24 24),Z5373,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1998 101),Z6892,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2944 121),Z7783,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3825⟩⟩,⟨⟨⟨Z183,Z4288,Z183,Z183⟩,⟨(R u91 Z1387 91),Z5641,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u14 14),(R (R Z7056 u24 24) u88 88),(R Z2355 u14 14),(R Z2355 u14 14)⟩,Z3205⟩,⟨⟨Z580,Z4476,Z580,Z580⟩,⟨(R u27 Z1554 27),Z5854,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u98 98),Z7289,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3380⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4664,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u104 Z1863 104),Z6726,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2783 120),(R Z7602 u85 85),(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3644⟩,⟨⟨Z1066,Z5409,Z1066,Z1066⟩,⟨(R u34 Z2128 34),Z6918,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u121 Z2976 121),(R Z7828 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1102,Z5432,Z1102,Z1102⟩,⟨(R (R Z2165 u98 98) u108 108),Z6928,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z7838,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z191,Z4304,Z191,Z191⟩,⟨(R u91 Z1393 91),Z5696,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2374 78),Z7086,(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3210⟩,⟨⟨(R Z591 u16 16),Z4490,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1565 27),(R (R Z5983 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2597,(R Z7326 u85 85),Z2597,Z2597⟩,Z3395⟩,⟨⟨Z894,Z4676,Z894,Z894⟩,⟨(R u37 Z1880 37),Z6739,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,(R (R Z7637 u24 24) u88 88),Z2797,Z2797⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5479,Z1148,Z1148⟩,⟨Z2224,(R (R Z6971 u24 24) u88 88),Z2224,Z2224⟩,Z3077⟩,⟨⟨Z300,Z4342,Z300,Z300⟩,⟨(R u91 Z1425 91),Z5755,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R Z7121 u108 108),Z2418,Z2418⟩,Z3268⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4536,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R Z1628 u24 24),(R (R Z6188 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2655,(R Z7379 u108 108),Z2655,Z2655⟩,Z3449⟩,⟨⟨Z930,Z4957,Z930,Z930⟩,⟨(R u101 Z1904 101),(R Z6814 u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2858,(R (R (R Z7670 u24 24) u88 88) u108 108),Z2858,Z2858⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4208,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5537,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2240,Z7007,Z2240,Z2240⟩,(R u121 Z3144 121)⟩,⟨⟨Z475,Z4386,Z475,Z475⟩,⟨Z1504,Z5782,Z1504,Z1504⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z7176 u24 24) u88 88),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3302⟩,⟨⟨(R u78 Z715 78),Z4584,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2687,(R (R Z7508 u24 24) u88 88),Z2687,Z2687⟩,Z3563⟩,⟨⟨(R u91 Z979 91),Z5268,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),Z6870,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2933 121),(R (R Z7686 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4254,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1371 27),Z5576,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2316 101),Z7032,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3194⟩,⟨⟨(R u27 Z531 27),Z4432,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u78 Z1538 78),Z5805,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u34 Z2544 34),Z7263,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3327⟩,⟨⟨Z768,Z4626,Z768,Z768⟩,⟨(R u34 Z1821 34),(R (R Z6492 u24 24) u88 88),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2760,(R (R (R Z7567 u24 24) u85 85) u88 88),Z2760,Z2760⟩,Z3616⟩,⟨⟨Z1035,Z5382,Z1035,Z1035⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6901,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u57 Z2949 57),Z7791,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4062,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1112,Z5447,Z1112,Z1112⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6952 u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7846,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4314,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1397 27),Z5718,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2386,(R Z7096 u85 85),Z2386,Z2386⟩,Z3234⟩,⟨⟨(R Z615 u108 108),Z4504,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1572 27),(R (R Z6056 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2619,(R (R Z7337 u24 24) u88 88),Z2619,Z2619⟩,Z3417⟩,⟨⟨Z904,Z4688,Z904,Z904⟩,⟨(R u101 Z1890 101),(R Z6757 u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2824,(R (R Z7641 u24 24) u88 88),Z2824,Z2824⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4110,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,Z5489,Z1194,Z1194⟩,⟨Z2228,(R (R Z6977 u24 24) u88 88),Z2228,Z2228⟩,(R Z3102 u108 108)⟩,⟨⟨Z326,Z4352,Z326,Z326⟩,⟨(R u91 Z1429 91),Z5761,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z7141,Z2430,Z2430⟩,Z3276⟩,⟨⟨(R u78 Z703 78),Z4548,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z6248 u24 24) u88 88),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2662,Z7386,Z2662,Z2662⟩,Z3493⟩,⟨⟨Z934,Z4988,Z934,Z934⟩,⟨(R u37 (R u34 Z1912 34) 37),(R (R Z6820 u24 24) u88 88),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z7674 u24 24) u88 88),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4222,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,Z5546,Z1330,Z1330⟩,⟨Z2244,(R Z7018 u108 108),Z2244,Z2244⟩,Z3158⟩,⟨⟨(R Z484 u14 14),Z4396,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1511,Z5789,Z1511,Z1511⟩,⟨(R u80 Z2471 80),Z7212,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3306⟩,⟨⟨Z724,Z4594,Z724,Z724⟩,⟨Z1773,(R (R Z6474 u24 24) u88 88),Z1773,Z1773⟩,⟨(R u120 Z2692 120),Z7513,(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3569⟩,⟨⟨Z989,Z5274,Z989,Z989⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6875,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2937 121),(R Z7716 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3816⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4266,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u91 Z1378 91),Z5587,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2335,Z7037,Z2335,Z2335⟩,Z3198⟩,⟨⟨(R u91 Z548 91),Z4446,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u78 Z1542 78),Z5820,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u34 Z2557 34),(R Z7276 u108 108),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3352⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4640,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1828,(R Z6636 u108 108),Z1828,Z1828⟩,⟨(R Z2775 u56 56),(R (R (R Z7573 u24 24) u85 85) u88 88),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3632⟩,⟨⟨(R Z1040 u88 88),Z5388,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2086 u33 33),(R Z6910 u108 108),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2953 57),(R Z7818 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4076,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,Z5462,Z1138,Z1138⟩,⟨Z2194,Z6956,Z2194,Z2194⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4324,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1401 27),Z5736,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R (R Z7109 u24 24) u88 88),Z2392,Z2392⟩,Z3258⟩,⟨⟨(R Z639 u14 14),Z4516,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1590 91),Z6091,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R (R Z7341 u24 24) u88 88),Z2642,Z2642⟩,Z3434⟩,⟨⟨Z913,Z4704,Z913,Z913⟩,⟨(R u101 Z1895 101),(R (R Z6794 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2833 120),(R (R Z7655 u24 24) u88 88),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5494,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2232,(R (R Z6981 u24 24) u88 88),Z2232,Z2232⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z350 u72 72),Z4364,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1494 u85 85),Z5769,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2434,(R Z7154 u108 108),Z2434,Z2434⟩,Z3291⟩,⟨⟨(R u78 Z707 78),Z4554,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u80 Z1648 80),Z6368,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2673 u56 56),Z7394,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3512⟩,⟨⟨(R u27 Z945 27),Z5020,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6825 u24 24) u88 88),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z7678 u24 24) u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4230,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1354,Z5552,Z1354,Z1354⟩,⟨Z2276,Z7023,Z2276,Z2276⟩,Z3174⟩,⟨⟨(R u78 Z498 78),Z4404,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1527,Z5795,Z1527,Z1527⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3313⟩,⟨⟨(R u80 Z753 80),Z4604,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1811,(R (R Z6482 u24 24) u88 88),Z1811,Z1811⟩,⟨(R u37 Z2703 37),Z7538,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩,⟨⟨(R Z1012 u24 24),Z5283,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1995 101),Z6882,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2941 121),(R Z7778 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3821⟩⟩,⟨⟨⟨Z175,Z4280,Z175,Z175⟩,⟨(R u91 Z1382 91),Z5616,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2352 u14 14),Z7048,(R Z2352 u14 14),(R Z2352 u14 14)⟩,Z3202⟩,⟨⟨(R u91 Z557 91),Z4468,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u78 Z1546 78),Z5850,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2582,Z7281,Z2582,Z2582⟩,Z3375⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4652,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u104 Z1850 104),(R (R Z6719 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2779 u56 56),(R (R (R Z7577 u24 24) u85 85) u88 88),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3639⟩,⟨⟨Z1051,Z5400,Z1051,Z1051⟩,⟨(R u121 Z2109 121),Z6914,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),(R Z7822 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5473,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R Z6962 u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3069⟩,⟨⟨(R u8 Z259 8),Z4334,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u91 Z1421 91),Z5751,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R (R Z7114 u24 24) u88 88),Z2406,Z2406⟩,Z3263⟩,⟨⟨(R u78 Z647 78),Z4526,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1597 91),(R (R Z6122 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7365,Z2647,Z2647⟩,Z3441⟩,⟨⟨Z922,Z4726,Z922,Z922⟩,⟨(R u101 Z1899 101),(R (R (R Z6806 u24 24) u85 85) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2839 120),(R (R Z7659 u24 24) u88 88),(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4200,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5515,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2236,Z7003,Z2236,Z2236⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4374,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1499 u85 85),Z5774,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2441,Z7163,Z2441,Z2441⟩,(R u120 Z3295 120)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4566,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6450 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2680 120),(R (R Z7503 u24 24) u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3521⟩,⟨⟨(R u91 Z970 91),Z5027,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1941 101),(R Z6849 u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R (R Z7682 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4246,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1358,Z5567,Z1358,Z1358⟩,⟨(R u101 Z2304 101),Z7028,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3187⟩,⟨⟨Z509,Z4416,Z509,Z509⟩,⟨(R u78 Z1534 78),Z5800,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 Z2525 121),(R (R Z7235 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3322⟩,⟨⟨(R u80 Z758 80),Z4616,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1815,(R (R Z6488 u24 24) u88 88),Z1815,Z1815⟩,⟨(R u101 Z2729 101),Z7554,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3591⟩,⟨⟨Z1018,Z5376,Z1018,Z1018⟩,⟨(R u101 Z1999 101),(R Z6894 u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2945 121),Z7785,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3830⟩⟩,⟨⟨⟨Z187,Z4290,Z187,Z187⟩,⟨(R u91 Z1388 91),Z5661,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u78 Z2359 78),Z7059,(R u78 Z2359 78),(R u78 Z2359 78)⟩,Z3206⟩,⟨⟨(R Z586 u16 16),Z4480,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1558 27),Z5872,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u98 98),(R (R Z7308 u24 24) u88 88),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3382⟩,⟨⟨(R u1 Z836 1),Z4666,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6727,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2790 120),(R (R Z7615 u85 85) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3645⟩,⟨⟨Z1067,Z5421,Z1067,Z1067⟩,⟨Z2130,(R Z6919 u85 85),Z2130,Z2130⟩,⟨(R u121 Z2977 121),(R Z7829 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4056,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1103,Z5436,Z1103,Z1103⟩,⟨(R Z2166 u108 108),Z6929,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2982 121),Z7842,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z192 u72 72),Z4306,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1394,Z5710,Z1394,Z1394⟩,⟨Z2376,(R Z7088 u108 108),Z2376,Z2376⟩,Z3211⟩,⟨⟨(R u80 Z596 80),Z4492,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1566 27),(R (R Z5984 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,(R (R Z7332 u24 24) u88 88),Z2600,Z2600⟩,Z3412⟩,⟨⟨Z896,Z4682,Z896,Z896⟩,⟨(R u37 Z1885 37),(R Z6741 u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,(R (R Z7638 u24 24) u88 88),Z2804,Z2804⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1164,Z5482,Z1164,Z1164⟩,⟨Z2225,(R (R Z6973 u24 24) u88 88),Z2225,Z2225⟩,(R Z3099 u108 108)⟩,⟨⟨(R u8 Z305 8),Z4344,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u91 Z1426 91),Z5758,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R Z7138 u108 108),Z2421,Z2421⟩,Z3270⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4542,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R Z1629 u16 16),(R Z6208 u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2656,(R Z7380 u108 108),Z2656,Z2656⟩,Z3464⟩,⟨⟨Z931,Z4958,Z931,Z931⟩,⟨Z1905,(R Z6815 u85 85),Z1905,Z1905⟩,⟨(R u120 Z2887 120),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4212,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5542,Z1307,Z1307⟩,⟨Z2241,Z7008,Z2241,Z2241⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z481 u14 14),Z4388,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1505,Z5786,Z1505,Z1505⟩,⟨(R u104 Z2463 104),Z7185,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3303⟩,⟨⟨(R u78 Z716 78),Z4586,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2688,(R (R Z7509 u24 24) u88 88),Z2688,Z2688⟩,Z3564⟩,⟨⟨(R u91 Z980 91),Z5269,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),Z6871,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2934 121),(R (R Z7687 u24 24) u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4256,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1372 27),Z5578,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2317 101),Z7033,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3195⟩,⟨⟨(R u91 Z541 91),Z4436,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1539,Z5814,Z1539,Z1539⟩,⟨(R u34 Z2547 34),(R Z7272 u108 108),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3337⟩,⟨⟨Z776,Z4628,Z776,Z776⟩,⟨(R u34 Z1822 34),(R Z6508 u108 108),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2762,(R (R (R Z7569 u24 24) u85 85) u88 88),Z2762,Z2762⟩,Z3618⟩,⟨⟨(R Z1036 u88 88),Z5383,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6903,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2950 57),Z7792,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z5448,Z1113,Z1113⟩,⟨Z2170,Z6953,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7850,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4318,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1398 27),Z5722,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R (R Z7100 u85 85) u108 108),Z2388,Z2388⟩,Z3240⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨(R u91 Z1580 91),(R Z6076 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,(R (R Z7338 u24 24) u88 88),Z2626,Z2626⟩,Z3420⟩,⟨⟨Z906,Z4690,Z906,Z906⟩,⟨(R u101 Z1891 101),Z6761,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2827 u56 56),(R (R Z7642 u24 24) u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5491,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2229,(R (R Z6978 u24 24) u88 88),Z2229,Z2229⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z347 u72 72),Z4358,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1430 91),Z5763,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,Z7142,Z2431,Z2431⟩,Z3277⟩,⟨⟨(R u78 Z704 78),Z4550,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u80 Z1635 80),(R Z6268 u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2663,Z7388,Z2663,Z2663⟩,Z3508⟩,⟨⟨Z935,Z5013,Z935,Z935⟩,⟨(R u37 Z1913 37),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z7675 u24 24) u88 88),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4224,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1331,Z5548,Z1331,Z1331⟩,⟨Z2245,(R Z7019 u108 108),Z2245,Z2245⟩,Z3166⟩,⟨⟨(R Z485 u14 14),Z4398,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1513,Z5790,Z1513,Z1513⟩,⟨(R u104 Z2475 104),(R (R (R Z7215 u24 24) u85 85) u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,(R u120 Z3307 120)⟩,⟨⟨Z739,Z4596,Z739,Z739⟩,⟨(R Z1786 u33 33),(R (R Z6476 u24 24) u88 88),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2693,(R Z7532 u108 108),Z2693,Z2693⟩,Z3570⟩,⟨⟨Z1005,Z5276,Z1005,Z1005⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6876,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2938 121),Z7719,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4272,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u91 Z1379 91),Z5596,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,(R (R Z7041 u24 24) u88 88),Z2341,Z2341⟩,Z3199⟩,⟨⟨(R u91 Z550 91),Z4448,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u78 Z1543 78),Z5822,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u34 Z2558 34),(R Z7277 u108 108),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3359⟩,⟨⟨(R u80 Z810 80),Z4644,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u34 Z1832 34),(R Z6644 u108 108),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2776 u56 56),(R (R (R Z7574 u24 24) u85 85) u88 88),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3633⟩,⟨⟨(R Z1041 u88 88),Z5390,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2093 121),Z6911,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),(R Z7819 u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z5465,Z1140,Z1140⟩,⟨Z2195,Z6957,Z2195,Z2195⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4326,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1402 27),Z5737,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2401,Z2401⟩,Z3259⟩,⟨⟨(R Z640 u14 14),Z4518,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1591 91),Z6092,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R (R Z7342 u24 24) u88 88),Z2644,Z2644⟩,Z3436⟩,⟨⟨Z918,Z4708,Z918,Z918⟩,⟨(R u101 Z1896 101),Z6797,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2834 120),(R (R Z7656 u24 24) u88 88),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),Z5496,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2233,Z6983,Z2233,Z2233⟩,(R u57 Z3118 57)⟩,⟨⟨Z352,Z4366,Z352,Z352⟩,⟨(R Z1495 u85 85),Z5771,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,(R Z7157 u108 108),Z2435,Z2435⟩,(R u120 Z3292 120)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4556,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z6402 u24 24) u85 85) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2674 120),(R (R (R Z7489 u24 24) u85 85) u88 88),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3515⟩,⟨⟨(R u27 Z954 27),Z5021,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6826 u24 24) u88 88),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2915 57),(R (R Z7679 u24 24) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,Z5556,Z1355,Z1355⟩,⟨(R u37 Z2278 37),Z7024,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3178⟩,⟨⟨Z501,Z4410,Z501,Z501⟩,⟨(R u78 Z1529 78),Z5796,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u57 Z2490 57),(R (R Z7232 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3317⟩,⟨⟨(R u80 Z754 80),Z4610,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1812,(R (R Z6484 u24 24) u88 88),Z1812,Z1812⟩,⟨(R u37 Z2708 37),(R Z7546 u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3578⟩,⟨⟨Z1013,Z5320,Z1013,Z1013⟩,⟨(R u101 Z1996 101),Z6883,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2942 121),(R Z7779 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3823⟩⟩,⟨⟨⟨Z177,Z4284,Z177,Z177⟩,⟨(R u91 Z1383 91),Z5617,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u14 14),Z7050,(R Z2353 u14 14),(R Z2353 u14 14)⟩,Z3203⟩,⟨⟨(R u91 Z558 91),Z4470,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1548,Z5851,Z1548,Z1548⟩,⟨(R Z2588 u98 98),Z7284,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3376⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4656,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u104 Z1851 104),Z6722,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2780 120),(R Z7584 u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3641⟩,⟨⟨Z1063,Z5403,Z1063,Z1063⟩,⟨Z2117,Z6915,Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R Z7824 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5474,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),(R Z6965 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3074⟩,⟨⟨(R u8 Z263 8),Z4336,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u91 Z1422 91),Z5752,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,(R (R Z7115 u24 24) u88 88),Z2412,Z2412⟩,Z3264⟩,⟨⟨(R u78 Z648 78),Z4528,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1598 91),Z6153,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z7366,Z2649,Z2649⟩,Z3445⟩,⟨⟨Z924,Z4728,Z924,Z924⟩,⟨(R u101 Z1901 101),(R (R Z6811 u85 85) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2840 120),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4202,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5516,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2237,Z7004,Z2237,Z2237⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),Z4376,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1500,Z5776,Z1500,Z1500⟩,⟨Z2447,Z7164,Z2447,Z2447⟩,(R u120 Z3298 120)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4568,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u34 Z1726 34),(R (R Z6452 u24 24) u88 88),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u120 Z2684 120),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3524⟩,⟨⟨(R u91 Z971 91),Z5029,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,Z6852,Z1958,Z1958⟩,⟨(R u121 Z2930 121),(R (R Z7683 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4248,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1363 27),Z5572,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),Z7029,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3188⟩,⟨⟨Z512,Z4420,Z512,Z512⟩,⟨Z1535,Z5801,Z1535,Z1535⟩,⟨(R u121 Z2529 121),(R (R Z7236 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3323⟩,⟨⟨(R u80 Z759 80),Z4620,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1817,(R (R Z6489 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u101 Z2734 101),Z7560,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3613⟩,⟨⟨Z1025,Z5377,Z1025,Z1025⟩,⟨(R u101 Z2000 101),Z6895,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2946,Z7787,Z2946,Z2946⟩,Z3833⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4292,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1389 91),Z5667,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z7061 u108 108),Z2367,Z2367⟩,Z3207⟩,⟨⟨(R Z587 u16 16),Z4484,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1559 27),Z5942,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u98 98),(R Z7313 u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3390⟩,⟨⟨(R u65 Z859 65),Z4668,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1875 37),Z6729,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2792 120),(R Z7627 u85 85),(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3647⟩,⟨⟨Z1095,Z5426,Z1095,Z1095⟩,⟨(R u34 Z2132 34),(R (R Z6920 u24 24) u88 88),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2978 121),(R Z7830 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4058,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1104,Z5441,Z1104,Z1104⟩,⟨(R (R Z2167 u98 98) u108 108),Z6930,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2999,Z7843,Z2999,Z2999⟩⟩,⟨⟨(R Z193 u72 72),Z4308,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1395 27),Z5714,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,Z7090,Z2382,Z2382⟩,Z3219⟩,⟨⟨(R u80 Z602 80),Z4496,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1570 27),Z5993,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,(R (R Z7334 u24 24) u88 88),Z2616,Z2616⟩,Z3413⟩,⟨⟨Z898,Z4684,Z898,Z898⟩,⟨(R u37 (R Z1888 u33 33) 37),Z6750,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨Z2806,(R (R Z7639 u24 24) u88 88),Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4098,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1169 u24 24),Z5485,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2226,(R (R (R Z6975 u24 24) u88 88) u108 108),Z2226,Z2226⟩,Z3100⟩,⟨⟨(R u8 Z308 8),Z4346,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1427 91),Z5759,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z7139,Z2427,Z2427⟩,Z3271⟩,⟨⟨(R u80 (R u78 Z701 78) 80),Z4544,(R u80 (R u78 Z701 78) 80),(R u80 (R u78 Z701 78) 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6220,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2657,(R Z7381 u108 108),Z2657,Z2657⟩,Z3488⟩,⟨⟨Z932,Z4960,Z932,Z932⟩,⟨(R u37 (R u34 Z1910 34) 37),(R Z6816 u85 85),(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R (R Z7672 u24 24) u88 88) u108 108),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1324,Z5544,Z1324,Z1324⟩,⟨Z2242,(R Z7016 u108 108),Z2242,Z2242⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z482 u14 14),Z4392,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1507,Z5787,Z1507,Z1507⟩,⟨(R u80 Z2465 80),(R (R Z7203 u24 24) u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u78 Z717 78),Z4588,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z6470 u24 24) u88 88),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u120 Z2690 120),(R (R Z7510 u24 24) u88 88),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3566⟩,⟨⟨(R u91 Z982 91),Z5270,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),Z6872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2935 121),(R Z7698 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3811⟩⟩,⟨⟨⟨Z141,Z4260,Z141,Z141⟩,⟨(R u27 Z1374 27),Z5579,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2325,Z7034,Z2325,Z2325⟩,Z3196⟩,⟨⟨(R u91 Z544 91),Z4440,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u78 Z1540 78),Z5817,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u34 Z2551 34),(R Z7274 u108 108),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3339⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4632,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1826,Z6592,Z1826,Z1826⟩,⟨Z2771,(R (R (R (R Z7571 u24 24) u85 85) u88 88) u108 108),Z2771,Z2771⟩,Z3619⟩,⟨⟨(R Z1037 u88 88),Z5384,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6905 u24 24) u88 88),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2951 57),Z7793,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5452,Z1114,Z1114⟩,⟨Z2175,Z6954,Z2175,Z2175⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4320,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1399 27),Z5723,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R Z7105 u85 85),Z2389,Z2389⟩,Z3247⟩,⟨⟨Z630,Z4508,Z630,Z630⟩,⟨(R u91 Z1584 91),Z6088,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R (R Z7339 u24 24) u88 88),Z2639,Z2639⟩,Z3432⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨(R u101 Z1893 101),(R (R Z6767 u24 24) u88 88),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2829 u56 56),(R (R (R Z7653 u24 24) u88 88) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5492,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2230,(R (R Z6979 u24 24) u88 88),Z2230,Z2230⟩,Z3105⟩,⟨⟨(R Z348 u72 72),Z4360,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1455,Z5765,Z1455,Z1455⟩,⟨Z2432,Z7143,Z2432,Z2432⟩,Z3280⟩,⟨⟨(R u78 Z705 78),Z4552,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u80 Z1642 80),Z6280,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2667,Z7389,Z2667,Z2667⟩,Z3509⟩,⟨⟨Z936,Z5014,Z936,Z936⟩,⟨(R u37 Z1914 37),(R (R Z6823 u24 24) u88 88),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z7676 u24 24) u88 88),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4226,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1350,Z5549,Z1350,Z1350⟩,⟨Z2248,(R Z7021 u108 108),Z2248,Z2248⟩,Z3172⟩,⟨⟨Z495,Z4400,Z495,Z495⟩,⟨Z1515,Z5793,Z1515,Z1515⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z7227 u24 24) u88 88),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,(R u120 Z3308 120)⟩,⟨⟨(R Z749 u16 16),Z4598,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1787 u33 33),(R (R Z6478 u24 24) u88 88),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2697,Z7534,Z2697,Z2697⟩,Z3572⟩,⟨⟨(R Z1010 u24 24),Z5277,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6879,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2939 121),Z7727,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3818⟩⟩,⟨⟨⟨Z161,Z4274,Z161,Z161⟩,⟨(R u91 Z1380 91),Z5606,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2350,(R Z7046 u108 108),Z2350,Z2350⟩,Z3200⟩,⟨⟨(R u91 Z554 91),Z4460,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1544,Z5829,Z1544,Z1544⟩,⟨(R u34 Z2560 34),Z7279,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3372⟩,⟨⟨(R u80 Z813 80),Z4648,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u34 Z1833 34),Z6680,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2777 u56 56),(R (R (R Z7575 u24 24) u85 85) u88 88),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3635⟩,⟨⟨Z1044,Z5394,Z1044,Z1044⟩,⟨(R u121 Z2102 121),Z6912,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2955 57),(R Z7820 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4082,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,Z5467,Z1141,Z1141⟩,⟨Z2214,Z6958,Z2214,Z2214⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4328,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1403 27),Z5741,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R (R Z7112 u24 24) u88 88),Z2403,Z2403⟩,Z3260⟩,⟨⟨(R Z642 u14 14),Z4520,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1592 91),Z6113,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,Z7351,Z2645,Z2645⟩,Z3437⟩,⟨⟨Z920,Z4722,Z920,Z920⟩,⟨(R u101 Z1897 101),(R Z6799 u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2836 120),(R (R Z7657 u24 24) u88 88),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4196,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1200 u85 85),Z5498,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2234,Z6990,Z2234,Z2234⟩,(R u121 Z3132 121)⟩,⟨⟨(R u8 Z354 8),Z4368,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1496,Z5772,Z1496,Z1496⟩,⟨Z2436,Z7159,Z2436,Z2436⟩,Z3293⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4560,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6404 u24 24) u85 85) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2678 120),(R Z7490 u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3517⟩,⟨⟨(R u91 Z964 91),Z5022,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6827 u24 24) u88 88),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2916 57),(R (R Z7680 u24 24) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4242,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,Z5558,Z1356,Z1356⟩,⟨(R u37 Z2285 37),Z7025,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3180⟩,⟨⟨(R u78 Z504 78),Z4412,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u78 Z1532 78),Z5797,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 Z2499 57),(R (R Z7233 u24 24) u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3319⟩,⟨⟨(R u80 Z755 80),Z4612,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1813,(R (R Z6485 u24 24) u88 88),Z1813,Z1813⟩,⟨(R u37 Z2710 37),(R Z7547 u108 108),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3579⟩,⟨⟨(R Z1014 u24 24),Z5321,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1997 101),(R (R Z6889 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2943 121),(R Z7780 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3824⟩⟩,⟨⟨⟨Z181,Z4286,Z181,Z181⟩,⟨(R u91 Z1384 91),Z5618,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u14 14),Z7051,(R Z2354 u14 14),(R Z2354 u14 14)⟩,Z3204⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨Z1553,Z5852,Z1553,Z1553⟩,⟨Z2589,Z7287,Z2589,Z2589⟩,Z3378⟩,⟨⟨(R u80 Z822 80),Z4662,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1854,(R Z6724 u108 108),Z1854,Z1854⟩,⟨(R u120 Z2781 120),(R Z7586 u85 85),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3642⟩,⟨⟨Z1065,Z5405,Z1065,Z1065⟩,⟨(R u34 Z2119 34),Z6916,(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨(R u121 Z2975 121),(R Z7827 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4090,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5475,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),(R Z6966 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3075⟩,⟨⟨(R Z272 u14 14),Z4338,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u91 Z1423 91),Z5753,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z7116 u24 24) u88 88),Z2414,Z2414⟩,Z3265⟩,⟨⟨Z670,Z4530,Z670,Z670⟩,⟨Z1606,Z6155,Z1606,Z1606⟩,⟨Z2650,Z7368,Z2650,Z2650⟩,Z3446⟩,⟨⟨Z927,Z4730,Z927,Z927⟩,⟨(R u101 Z1902 101),(R Z6812 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2841 120),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4204,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5532,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2238,Z7005,Z2238,Z2238⟩,(R u121 Z3142 121)⟩,⟨⟨Z455,Z4380,Z455,Z455⟩,⟨Z1501,Z5778,Z1501,Z1501⟩,⟨(R (R Z2457 u16 16) u40 40),Z7165,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4572,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z6458 u24 24) u88 88),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u120 Z2685 120),(R (R Z7506 u24 24) u88 88),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3525⟩,⟨⟨(R u91 Z973 91),Z5033,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),Z6855,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2931 121),(R (R Z7684 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4250,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1364 27),Z5574,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),Z7030,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3192⟩,⟨⟨(R u27 Z518 27),Z4424,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u78 Z1536 78),Z5802,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2537,(R (R Z7237 u24 24) u88 88),Z2537,Z2537⟩,Z3325⟩,⟨⟨(R u80 Z760 80),Z4622,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1818,(R (R Z6490 u24 24) u88 88),Z1818,Z1818⟩,⟨(R Z2748 u85 85),Z7563,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3614⟩,⟨⟨Z1029,Z5379,Z1029,Z1029⟩,⟨(R u104 Z2042 104),Z6896,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u57 Z2947 57),Z7788,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3835⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4296,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1390 91),Z5671,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u78 Z2368 78),Z7063,(R u78 Z2368 78),(R u78 Z2368 78)⟩,Z3208⟩,⟨⟨(R Z588 u16 16),Z4486,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1560 27),(R (R Z5981 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u98 98),Z7314,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3392⟩,⟨⟨Z883,Z4670,Z883,Z883⟩,⟨(R u37 Z1876 37),Z6730,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2793 120),(R (R Z7634 u24 24) u88 88),(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3649⟩,⟨⟨Z1100,Z5428,Z1100,Z1100⟩,⟨(R u34 Z2135 34),Z6923,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2979 121),Z7835,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25840 ok25840)
