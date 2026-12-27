import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080958477897957420) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 140749501890574) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862469153) (lf 8191345237617185357836) (lf 70922862469153) (lf 70922862469153)) (node (lf 1040503) (lf 1071946878650351652) (lf 1040503) (lf 1040503))) (node (node (lf 7379454317793767399558) (lf 1080956279210246184) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390243469) (lf 1112518865097424988) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174882961) (lf 120952453791758) (lf 16174882961) (lf 16174882961)) (node (lf 9445881518900173848766) (lf 122057602613296) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 48930482233365) (lf 9150368770466037219352) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855301943827363070096) (lf 6936741458422261956616) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038111) (lf 1062930883168370708) (lf 14967038111) (lf 14967038111)) (lf 3260709)) (node (node (lf 999903581619609750) (lf 9150449846254446313516) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 105015911211163) (lf 9445399575458545303564) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135039063399366828) (lf 140747824168986) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3383707))) (node (node (node (lf 1335443) (lf 1144019867797536832) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 87968916897824) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933595480224) (lf 81369766199310) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8389615675) (lf 96768432144426) (lf 8389615675) (lf 8389615675))) (node (node (lf 97316510998665) (lf 864793392700719162) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189349391) (lf 6493884492663606050824) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832803989) (lf 6936669407425293664276) (lf 14832803989) (lf 14832803989)) (node (lf 17249067257) (lf 1153024867290513468) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269787) (lf 783720896249823260) (lf 1269787) (lf 1269787)) (node (lf 134702859460757) (lf 8117414143935113560072) (lf 134702859460757) (lf 134702859460757)) (node (lf 15504023779) (lf 9445804903823055896596) (lf 15504023779) (lf 15504023779)) (lf 3424565)) (node (node (lf 12953329823) (lf 9372081002112122585152) (lf 12953329823) (lf 12953329823)) (node (lf 68723570860061) (lf 8191075021639542636556) (lf 68723570860061) (lf 68723570860061)) (node (lf 9372026984762097385646) (lf 792721501253402656) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 131951060148336))) (node (node (node (lf 11074183301) (lf 711652313672171544) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 93464394358826) (lf 1417261) (lf 1417261)) (node (lf 1035945575865450695) (lf 792721498568917006) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68726792364093) (lf 8191345254109859774506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 1135043455203901560) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 9126920200) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106505241) (lf 8781370836397368541204) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 8781650087062056714310) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1080969471201902620) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023615) (lf 8707854069482969071624) (lf 2023615) (lf 2023615)) (node (lf 1892455) (lf 6936768489915630878746) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 88253503491431971867082756) (lf 1112510063367127048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 765688908372852748) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175177905) (lf 1071944679627096096) (lf 16175177905) (lf 16175177905)) (lf 94567328481308))) (node (node (node (lf 9740061028098481635332) (lf 109960827043868) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1112510067527876678) (lf 59926672416781) (lf 59926672416781)) (node (lf 128657491869834) (lf 990885382684229646) (lf 128657491869834) (lf 128657491869834)) (node (lf 9445872513900345131196) (lf 8707709976285125509168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7822230218758660702340) (lf 6346391613663047041048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 8191047997842755108872) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810525) (lf 8781442893991406600212) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1071986461069115480) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 8855301933377975222302) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 76971719639052) (lf 16711688377) (lf 16711688377)) (node (lf 16846250155) (lf 8781541976481743814682) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 999897532962947084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 103363488743436) (lf 8523358271) (lf 8523358271)) (node (lf 1859763) (lf 8117360116132747804708) (lf 1859763) (lf 1859763)) (lf 837756401438113822)))) (node (node (node (node (lf 286727) (lf 1080959577409585198) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 98416223518740) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228421268288176160) (lf 9445723834631716569100) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2023655) (lf 8707854084876131860516) (lf 2023655) (lf 2023655))) (node (node (lf 1400971) (lf 900814493138354220) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 14899634270) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 130849266401294) (lf 14698586323) (lf 14698586323)) (node (lf 70927023841393) (lf 129754184122416) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88520954929301) (lf 8855401009271242670104) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482931) (lf 8191120055436793167880) (lf 1482931) (lf 1482931)) (node (lf 9371950412022486253726) (lf 120956211920916) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522857)) (node (node (lf 35736342749213) (lf 8855401021365870575662) (lf 35736342749213) (lf 35736342749213)) (node (lf 9224227824150620029098) (lf 6936669403027247153164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69826572574767) (lf 6272631663363885400096) (lf 69826572574767) (lf 69826572574767)) (lf 83572548526104))) (node (node (node (lf 1409359877) (lf 1135017066589290568) (lf 1409359877) (lf 1409359877)) (node (lf 1342104577880981547) (lf 16577200160) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14295834757) (lf 1071938082556772366) (lf 14295834757) (lf 14295834757)) (node (lf 16980598971) (lf 8707709972986590625834) (lf 16980598971) (lf 16980598971))) (node (node (lf 97317584773257) (lf 1116998270368809024) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524510375) (lf 8190984947447971807240) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 84672327663636) (lf 1761367) (lf 1761367)) (node (lf 17249050865) (lf 129754989428796) (lf 17249050865) (lf 17249050865))) (node (node (lf 1270046982769180699) (lf 837768490630152220) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9002839869819446395028) (lf 8191246156226359771144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15504007331) (lf 8117288053041151606810) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 12953329809) (lf 9372063014101892137072) (lf 12953329809) (lf 12953329809)) (node (lf 68723839311901) (lf 6493992581253686394892) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129856946225) (lf 8781442900588476366880) (lf 62129856946225) (lf 62129856946225)) (lf 83572212072472))) (node (node (node (lf 1006706695) (lf 864774701003046936) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 12013879338) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 999887084514967566) (lf 1646665) (lf 1646665)) (node (lf 141304224768237) (lf 122057199960106) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 29139004497941) (lf 756688302966538264) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 6936642379230459625480) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426767385) (lf 8707601874500905631764) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 8781713137456840015942) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069837) (lf 1080981565829988380) (lf 51129237069837) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 8707863076682223829000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108016365720846534) (lf 96767358402586) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195229)) (node (node (lf 99517145063587) (lf 1112519958971924488) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472885) (lf 8781415867995595816972) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056437) (lf 122056528871456) (lf 2056437) (lf 2056437)) (lf 109960491499548))) (node (node (node (lf 9740205152083657170948) (lf 138548129792028) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59927477723149) (lf 1112519963132674118) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695943) (lf 990888681219162126) (lf 1695943) (lf 1695943)) (node (lf 9445872510601273245884) (lf 108863462883376) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10268893331) (lf 7822131139562495524888) (lf 10268893331) (lf 10268893331)) (node (lf 132503030833321) (lf 6936696422425988169736) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980353243) (lf 103364025614356) (lf 16980353243) (lf 16980353243)) (node (lf 3244315) (lf 8707863122861712195676) (lf 3244315) (lf 3244315))) (node (node (lf 52229017165839) (lf 7084387486198430908456) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 5682263784414951669772) (lf 1531963) (lf 1531963)) (node (lf 13429788193594314358828) (lf 1062934181703254042) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3482023)) (node (node (lf 3154452519) (lf 1062947927746248716) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 8117459182130410602508) (lf 12953575583) (lf 12953575583)) (node (lf 8121131109) (lf 7305757420083579682852) (lf 8121131109) (lf 8121131109)) (lf 963857191004717086)))) (node (node (node (node (lf 1138821) (lf 864793392365174842) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 806232304564568090) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171377) (lf 129751768203276) (lf 106115557171377) (lf 106115557171377)) (node (lf 13872496543863466033208) (lf 8781650068370359042084) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 774698310208405636) (lf 837765197866680366) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884109) (lf 1153043562411065438) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 1071977664975962126) (lf 14698569875) (lf 14698569875)) (node (lf 70927023743041) (lf 8117459208518689669180) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 101715631349909) (lf 864777994168942620) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 792708307113869320) (lf 1482805) (lf 1482805)) (node (lf 2105567) (lf 122055723565076) (lf 2105567) (lf 2105567)) (lf 3260715)) (node (node (lf 1297054836638056472) (lf 9298023806540972556346) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1548349) (lf 8191048000041778364428) (lf 1548349) (lf 1548349)) (node (lf 132507192090799) (lf 90170691190816) (lf 132507192090799) (lf 132507192090799)) (lf 94567664803884))) (node (node (node (lf 2483200005) (lf 1135024763170685014) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 846775147242684452) (lf 129204361732267) (lf 129204361732267)) (node (lf 15302459524) (lf 846761396367736846) (lf 15302459524) (lf 15302459524)) (node (lf 16846250171) (lf 108863060230186) (lf 16846250171) (lf 16846250171))) (node (node (lf 792721505079361672) (lf 1035937875122503752) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131403384971431) (lf 9445363544462503018504) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951430) (lf 6493974571253223391252) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248952513) (lf 1062958370959065158) (lf 17248952513) (lf 17248952513))) (node (node (lf 981871590588432522) (lf 1035926877187244060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564857) (lf 990866690986934280) (lf 1564857) (lf 1564857)) (node (lf 15906676963) (lf 90170288537626) (lf 15906676963) (lf 15906676963)) (lf 3350935)) (node (node (lf 11208532131) (lf 1112470480947937288) (lf 11208532131) (lf 11208532131)) (node (lf 68723570745373) (lf 8117306059743079727116) (lf 68723570745373) (lf 68723570745373)) (node (lf 1657395039200722992) (lf 103364830920736) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 864774700667502616))) (node (node (node (lf 11208302727) (lf 1026904287588679704) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 135801497911344) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512009) (lf 765702099425329166) (lf 13490512009) (lf 13490512009)) (node (lf 141304224719085) (lf 130853293113386) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840616371454885892) (lf 900803493189877784) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124826914795126824) (lf 8191020976244990836744) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846135515) (lf 8707628896098669903892) (lf 16846135515) (lf 16846135515)) (node (lf 3211535) (lf 1062970465587003480) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521685) (lf 1144052852273938460) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120705081) (lf 140746616209416) (lf 8120705081) (lf 8120705081)) (node (lf 16040960235) (lf 8117414153830718210074) (lf 16040960235) (lf 16040960235)) (lf 3162463)) (node (node (lf 99517413531813) (lf 806237801183264780) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 8117360102938608271372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2056439) (lf 765702102512386084) (lf 2056439) (lf 2056439)) (lf 126453166161948))) (node (node (node (lf 92919001325701) (lf 900806796556959774) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577771) (lf 2023512) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1153018270220419086) (lf 16040714439) (lf 16040714439)) (node (lf 115457101795695841518534718) (lf 11811881008) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546515) (lf 6641602569237720039448) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607913) (lf 8707583853505326350344) (lf 132504104607913) (lf 132504104607913)) (node (lf 192422991355990) (lf 8191246162823429537812) (lf 192422991355990) (lf 192422991355990)) (node (lf 3178785) (lf 140752253354076) (lf 3178785) (lf 3178785))) (node (node (lf 105014166282395) (lf 6862999537914772619308) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665770) (lf 6936642381429482881036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 130307900350637) (lf 120956614574106) (lf 130307900350637) (lf 130307900350637)) (lf 3424633)) (node (node (lf 11342766215) (lf 12013207566) (lf 11342766215) (lf 11342766215)) (node (lf 17114325179) (lf 8781541968785162420236) (lf 17114325179) (lf 17114325179)) (node (lf 16712114357) (lf 8781496945983028166692) (lf 16712114357) (lf 16712114357)) (lf 1144001176099864606)))) (node (node (node (node (lf 1204359) (lf 963875882702389312) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 1112482577186635808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115288670369) (lf 9445795892225754628108) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905708437688) (lf 9445804912619148918820) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 148437156880390) (lf 1035923581471342638) (lf 148437156880390) (lf 148437156880390)) (node (lf 8707709976289488486540) (lf 17181335680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832804051) (lf 15838576654) (lf 14832804051) (lf 14832804051)) (node (lf 70926621089857) (lf 999902477678215228) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 828750302635278484) (lf 1080950779503951900) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447573) (lf 8707655911099364409352) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810593) (lf 129752305074196) (lf 1810593) (lf 1810593)) (lf 3211569)) (node (node (lf 88521357598865) (lf 9298239982621621616704) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064504365) (lf 6493974566855176880140) (lf 33539064504365) (lf 33539064504365)) (node (lf 9372026984762366017742) (lf 8117333092335960277024) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 109960827592776))) (node (node (node (lf 1122437) (lf 1135043454868357240) (lf 1122437) (lf 1122437)) (node (lf 8633859947400709554314) (lf 12013830180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 56630687899719) (lf 1062934181702746126) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926889558109) (lf 11409227818) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10134659219) (lf 1080981567977685078) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731410602) (lf 738665108095483912) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 9076798001593970114710) (lf 8117288049742616723476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 8707854103567829532742) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 864793387331960860) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466535) (lf 1071931485487562760) (lf 1466535) (lf 1466535)) (node (lf 134706081079461) (lf 765696604954247194) (lf 134706081079461) (lf 134706081079461)) (lf 3522881)) (node (node (lf 15235113123) (lf 1112497968739041288) (lf 15235113123) (lf 15235113123)) (node (lf 95509714830349899516968988) (lf 8781388846397831544844) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248952559) (lf 990879885126467616) (lf 17248952559) (lf 17248952559)) (lf 1134990678310223896))) (node (node (node (lf 891803995751907463) (lf 86871082516508) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 26941055082509) (lf 103362079686716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695883) (lf 999889283538255886) (lf 1695883) (lf 1695883)) (node (lf 139104664527037) (lf 846773492874969136) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117110136316053) (lf 1080947480969052184) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 5903651732698609958920) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967070875) (lf 792714904183635988) (lf 14967070875) (lf 14967070875)) (node (lf 3326223) (lf 1062971565098647640) (lf 3326223) (lf 3326223))) (node (node (lf 33537050976269) (lf 8855193846986918133790) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622745) (lf 693631310173945868) (lf 12416622745) (lf 12416622745)) (node (lf 16040943843) (lf 8117459189826991996954) (lf 16040943843) (lf 16040943843)) (lf 3318163)) (node (node (lf 125906229502117) (lf 1112492471449255948) (lf 125906229502117) (lf 125906229502117)) (node (lf 1135012671898681516) (lf 9445525676248111906828) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056419) (lf 8707628904894762926116) (lf 2056419) (lf 2056419)) (lf 139647305891868))) (node (node (node (lf 6198790635083801870468) (lf 1116979578671136798) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460059277) (lf 140746079264856) (lf 103915460059277) (lf 103915460059277)) (node (lf 1974479) (lf 1071960072789655566) (lf 1974479) (lf 1974479)) (node (lf 140204578824415) (lf 120958090969136) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14429642887) (lf 9371720692151699734552) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 8117306057544056471560) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070935) (lf 9445624759837960749076) (lf 14967070935) (lf 14967070935)) (node (lf 3326241) (lf 8781713150650979549278) (lf 3326241) (lf 3326241))) (node (node (lf 122608365592731) (lf 9297996777246626889772) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001528627387) (lf 8191020978444014092300) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135039063399416036) (lf 8707863086577828479002) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391869)) (node (node (lf 11745419399) (lf 1466382) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 9395961868) (lf 1581121) (lf 1581121)) (node (lf 16443547861) (lf 990882084149723172) (lf 16443547861) (lf 16443547861)) (lf 783720902490964012))))) (node (node (node (node (node (lf 155653) (lf 1116987274916986924) (lf 155653) (lf 155653)) (node (lf 10920724719606218145828) (lf 1112485874916261908) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 96716463925156082222497824) (lf 120955675049996) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 974951) (lf 1153011673150980132) (lf 974951) (lf 974951))) (node (node (lf 7379454317793767399556) (lf 783720902826508332) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577765) (lf 1071977669606621276) (lf 130304007577765) (lf 130304007577765)) (node (lf 1974417) (lf 122052099637262) (lf 1974417) (lf 1974417)) (node (lf 9408965512754617893054) (lf 8707863098672456384560) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48929945329673) (lf 8855337958876459368472) (lf 48929945329673) (lf 48929945329673)) (node (lf 434227) (lf 7305676339897124077576) (lf 434227) (lf 434227)) (node (lf 17114587343) (lf 1071938082557329428) (lf 17114587343) (lf 17114587343)) (lf 3309861)) (node (node (lf 999903581552459926) (lf 9298023798844391161900) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001528610971) (lf 5903651734897633214476) (lf 138001528610971) (lf 138001528610971)) (node (lf 1957999) (lf 8781713113267584204826) (lf 1957999) (lf 1957999)) (lf 3408255))) (node (node (node (lf 729663413244969092) (lf 963880280748900424) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 32438747488291) (lf 990890335050367008) (lf 32438747488291) (lf 32438747488291)) (node (lf 9445602264933327044768) (lf 990873288056143886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114833147) (lf 8707655929791062081578) (lf 17114833147) (lf 17114833147))) (node (node (lf 9731940489) (lf 900825488254632000) (lf 9731940489) (lf 9731940489)) (node (lf 61026184060971) (lf 6936606350433440595976) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007206549) (lf 693635712381304852) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249067249) (lf 120958896275516) (lf 17249067249) (lf 17249067249))) (node (node (lf 32437673631771) (lf 864785690750451740) (lf 32437673631771) (lf 32437673631771)) (node (lf 6936804533563976614036) (lf 103363220307976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15772459235) (lf 6493974574551758274586) (lf 15772459235) (lf 15772459235)) (lf 3359031)) (node (node (lf 106113677861009) (lf 9372026971011221946454) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221977645) (lf 87970325725196) (lf 35738221977645) (lf 35738221977645)) (node (lf 9372022478413690945710) (lf 8117360113933724549152) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 136349106659448))) (node (node (node (lf 1220741) (lf 774702708455473176) (lf 1220741) (lf 1220741)) (node (lf 26941055131685) (lf 98417699913770) (lf 26941055131685) (lf 26941055131685)) (node (lf 963883583378350214) (lf 846764694902669326) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 114852675792889672658419772) (lf 120957688315946) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 1144050654458658936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 1071931485486956552) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882073) (lf 7305649324896429572116) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 129755660517446) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025429) (lf 1116998268757737500) (lf 33537051025429) (lf 33537051025429)) (node (lf 1368215) (lf 8781641045777941495816) (lf 1368215) (lf 1368215)) (node (lf 108203214782563297027211302) (lf 792718202718519322) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663)) (node (node (lf 88255274378863047984037892) (lf 12013600776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 8117333081340843999244) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248952497) (lf 1153009474127724576) (lf 17248952497) (lf 17248952497)) (lf 95666840125468))) (node (node (node (lf 9740205143286557491204) (lf 116557896908828) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 999907980940656710) (lf 33538124849165) (lf 33538124849165)) (node (lf 893021) (lf 11408850958) (lf 893021) (lf 893021)) (node (lf 9445872513900345000124) (lf 891809489148756016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 954862087049461892) (lf 6420178589958019465240) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030849681) (lf 84671522357256) (lf 132503030849681) (lf 132503030849681)) (node (lf 68725718556701) (lf 7305757411287486660628) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375385) (lf 1153051255569743960) (lf 3375385) (lf 3375385))) (node (node (lf 18144022454287) (lf 8855401012569777553438) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 9395355660) (lf 12416524441) (lf 12416524441)) (node (lf 9224444023324234498218) (lf 990876586591584282) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3309935)) (node (node (lf 8412526037914533249156) (lf 1112511163147206668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341791) (lf 8707709956493916209164) (lf 4228341791) (lf 4228341791)) (node (lf 1728691) (lf 8191147092427720228900) (lf 1728691) (lf 1728691)) (lf 864777999202385950)))) (node (node (node (node (lf 286739) (lf 1116988374428614702) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 12013699092) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268019740704) (lf 122055186694156) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2023639) (lf 8781641061171104284708) (lf 2023639) (lf 2023639))) (node (node (lf 1155085) (lf 963864887921655852) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 16577708126) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 140746079010830) (lf 14295916691) (lf 14295916691)) (node (lf 70927023841345) (lf 130853695766576) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 84122774184073) (lf 756691601501437980) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532083) (lf 93467615510536) (lf 1532083) (lf 1532083)) (node (lf 1827037) (lf 8707854076080038838292) (lf 1827037) (lf 1827037)) (lf 3162411)) (node (node (lf 35736342749209) (lf 7084387492795500675124) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150620029082) (lf 7305604284502109274124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69826438291503) (lf 6936714450018637217824) (lf 69826438291503) (lf 69826438291503)) (lf 9664815132))) (node (node (node (lf 2483101701) (lf 1135023663659057236) (lf 2483101701) (lf 2483101701)) (node (lf 1342104577746755618) (lf 1112518861070893088) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 15369576581) (lf 1153002877057400846) (lf 15369576581) (lf 15369576581)) (node (lf 17114816747) (lf 8781496949281563050026) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805715081) (lf 1135012668878323776) (lf 10805715081) (lf 10805715081)) (node (lf 105015240155307) (lf 76974940848136) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775721031) (lf 8707556838504631844884) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249050817) (lf 140750105870396) (lf 17249050817) (lf 17249050817))) (node (node (lf 1270046982634954770) (lf 864790088797028380) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9002857884217955877012) (lf 108860778528776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15772442787) (lf 87971265249306) (lf 15772442787) (lf 15772442787)) (lf 3440955)) (node (node (lf 864779649745617040) (lf 9372081028500401651824) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 33538661785629) (lf 6936714439023520940044) (lf 33538661785629) (lf 33538661785629)) (node (lf 70926084202545) (lf 9445525687243228184608) (lf 70926084202545) (lf 70926084202545)) (lf 711652313336627224))) (node (node (node (lf 4764803079) (lf 900803498022076440) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 1062947929759514666) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933166964745) (lf 10737680398) (lf 48933166964745) (lf 48933166964745)) (node (lf 139105067180253) (lf 8707863095373921501226) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83417800140907063963435012) (lf 783709901133414424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 7305577260705321746440) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691760790363645214744) (lf 8781388850795878055956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260685) (lf 9445795924111591833670) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569883) (lf 1135039055815114780) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515577) (lf 8781650052977196253192) (lf 1515577) (lf 1515577)) (node (lf 1108016365720846502) (lf 8707655920994969059354) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244381)) (node (node (lf 125905424130211) (lf 1112477078286237708) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472877) (lf 6936768482219049484300) (lf 139101174472877) (lf 139101174472877)) (node (lf 2007267) (lf 129753110380576) (lf 2007267) (lf 2007267)) (lf 116557561364508))) (node (node (node (lf 84122371432583) (lf 774706006990356510) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 122057803939928) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 999895880608120846) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 8707755012281399296048) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 8855148807692109463576) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766673) (lf 8117288043145546956808) (lf 106114751766673) (lf 106114751766673)) (node (lf 16980353237) (lf 8707709960891962720276) (lf 16980353237) (lf 16980353237)) (node (lf 3277083) (lf 8781650099156684619868) (lf 3277083) (lf 3277083))) (node (node (lf 34636696870927) (lf 7084333445201925619756) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638710399003) (lf 5903624713299868942348) (lf 34638710399003) (lf 34638710399003)) (node (lf 132507057873125) (lf 1071941381092212762) (lf 132507057873125) (lf 132507057873125)) (lf 3539313)) (node (node (lf 3154436131) (lf 1112519959240359948) (lf 3154436131) (lf 3154436131)) (node (lf 17114341567) (lf 8191246158425383026700) (lf 17114341567) (lf 17114341567)) (node (lf 16980582645) (lf 846766895805202468) (lf 16980582645) (lf 16980582645)) (lf 1080950781316562974)))) (node (node (node (node (lf 1204357) (lf 1116994971498381370) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1112510064575086618) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115557171361) (lf 130851279847436) (lf 106115557171361) (lf 106115557171361)) (node (lf 140754200477940) (lf 129753378816036) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 94567463469188) (lf 864786795630952494) (lf 94567463469188) (lf 94567463469188)) (node (lf 6936768500368374268044) (lf 15839158380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981902380739747986) (lf 14898937870) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 70926889590897) (lf 108864268189756) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 101715094446217) (lf 900806791724777500) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661720085) (lf 8117360100739585015816) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826977) (lf 8707863083279293595668) (lf 1826977) (lf 1826977)) (lf 3309867)) (node (node (lf 1297071879269629980) (lf 9371846814931498893376) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 35738222026805) (lf 84671790792716) (lf 35738222026805) (lf 35738222026805)) (node (lf 140203907735727) (lf 6494019613846566944800) (lf 140203907735727) (lf 140203907735727)) (lf 95667176431662))) (node (node (node (lf 9463472261) (lf 1117024658312331376) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 98417297260580) (lf 102815948431523) (lf 102815948431523)) (node (lf 125358554284164) (lf 84668301131790) (lf 125358554284164) (lf 125358554284164)) (node (lf 16846119099) (lf 8707755008982864412714) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 1080973871396290632) (lf 1204243) (lf 1204243)) (node (lf 131404458746027) (lf 666607512983814152) (lf 131404458746027) (lf 131404458746027)) (node (lf 1108007568553951382) (lf 6936696429023057936404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9482770506747171700928) (lf 1071965570348023878) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 981886983952621706) (lf 1080962874132037660) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515687) (lf 999873890375893000) (lf 1515687) (lf 1515687)) (node (lf 130307497681061) (lf 8781388854094412939290) (lf 130307497681061) (lf 130307497681061)) (lf 3375425)) (node (node (lf 11476967587) (lf 806229004821676040) (lf 11476967587) (lf 11476967587)) (node (lf 95507501207548606221221916) (lf 8191093036038052151308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141303419363565) (lf 8707709967489032486944) (lf 141303419363565) (lf 141303419363565)) (lf 900803497686532120))) (node (node (node (lf 13355786375) (lf 1080947483117223960) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 1112511165563125808) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646729) (lf 792723697592205326) (lf 1646729) (lf 1646729)) (node (lf 141304224653533) (lf 140748897910826) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371656237060) (lf 954846689523630104) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678124) (lf 81372987424776) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832853147) (lf 8781415872393642328084) (lf 14832853147) (lf 14832853147)) (node (lf 3244303) (lf 1071977664975962200) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477261) (lf 6420223629252828135454) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825541145) (lf 8781713103371979554824) (lf 3825541145) (lf 3825541145)) (node (lf 15906726115) (lf 103364428267546) (lf 15906726115) (lf 15906726115)) (lf 3211615)) (node (node (lf 125905692598437) (lf 806241099718197260) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135012671898730676) (lf 8191147079233580695564) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 2023651) (lf 8117333094534983532580) (lf 2023651) (lf 2023651)) (lf 131950724382748))) (node (node (node (lf 92919001391241) (lf 954849992085504030) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059301) (lf 129754385449048) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 103359999082510) (lf 16040845519) (lf 16040845519)) (node (lf 141304358985967) (lf 1062946276331159600) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14429642899) (lf 7084324427007554584600) (lf 14429642899) (lf 14429642899)) (node (lf 132503030800529) (lf 6272631650169745866760) (lf 132503030800529) (lf 132503030800529)) (node (lf 192420910907422) (lf 108861583835156) (lf 192420910907422) (lf 192420910907422)) (node (lf 3211553) (lf 8781713149551467921500) (lf 3211553) (lf 3211553))) (node (node (lf 122606352326811) (lf 7084360466799689891884) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 7305577262904345001996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139104396091621) (lf 8707854079378573721626) (lf 139104396091621) (lf 139104396091621)) (lf 3449251)) (node (node (lf 15503532199) (lf 16576610318) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 9445624755439914237964) (lf 12819226783) (lf 12819226783)) (node (lf 16980549861) (lf 8117459195324550135844) (lf 16980549861) (lf 16980549861)) (lf 774711504212951080)))) (node (node (node (node (lf 1335431) (lf 1080969473014235200) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 1112492472791433248) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7121298999747529801888) (lf 9445804899425009385484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140754200477880) (lf 6936768498711723900970) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 148437157003279) (lf 1080959577745129518) (lf 148437157003279) (lf 148437157003279)) (node (lf 8707709974640019669132) (lf 5460866824533992112136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510330785941) (lf 15972810766) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304359002353) (lf 12617187388) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 828746454143238280) (lf 783718697226534940) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973625493) (lf 8781442887394336833544) (lf 101716973625493) (lf 101716973625493)) (node (lf 17248788641) (lf 130851816718356) (lf 17248788641) (lf 17248788641)) (lf 3244337)) (node (node (lf 106113677910169) (lf 9372026958916594040896) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 6936696424625011425292) (lf 33539064504349) (lf 33539064504349)) (node (lf 9372026984762366017710) (lf 93469226123296) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 116557897359444))) (node (node (node (lf 10000375941) (lf 1144050654123114616) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 16577232932) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1468220762355195910) (lf 1153006175592333326) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 70926889492573) (lf 1062942977796276266) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403094675) (lf 1117024658647875696) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731410598) (lf 846751500762988552) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 48934106603593) (lf 8191075026037589147668) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 8781641079862801956934) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 1135009369000722460) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 1152996279988191240) (lf 1466519) (lf 1466519)) (node (lf 15906676901) (lf 8191120065332397817882) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 98415418212360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187765) (lf 6494019602851450667020) (lf 106115557187765) (lf 106115557187765)) (node (lf 16175194289) (lf 999887084515426336) (lf 16175194289) (lf 16175194289)) (lf 1143997877564981272))) (node (node (node (lf 1122313) (lf 94567664025628) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 990895284127760444) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 11006148622) (lf 1925339) (lf 1925339)) (node (lf 139104664395965) (lf 8117414165925346115632) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 810731505810817156) (lf 1116976278524887064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106114751783081) (lf 6936669400828223897608) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 8117360107336654782484) (lf 14698569883) (lf 14698569883)) (node (lf 3178773) (lf 1071978764487606360) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 7895981169550786134046) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622837) (lf 720652908340822028) (lf 16711622837) (lf 16711622837)) (node (lf 16846282987) (lf 8191246166121964421146) (lf 16846282987) (lf 16846282987)) (lf 3342687)) (node (node (lf 125906229436549) (lf 891811141905858572) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592315) (lf 7305757406889440149516) (lf 4362592315) (lf 4362592315)) (node (lf 2056403) (lf 8781415881189735350308) (lf 2056403) (lf 2056403)) (lf 774706006654812190))) (node (node (node (lf 7379382255801213173892) (lf 774711504548495400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884139) (lf 14765416540) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695889) (lf 999907975236206606) (lf 1695889) (lf 1695889)) (node (lf 9445881521099734106334) (lf 8707854091473201627184) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7895918115861830975622) (lf 7084333434206809341976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 90169080578056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 17114587355) (lf 990873288056700948) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 130857722298476) (lf 3178789) (lf 3178789))) (node (node (lf 855771900802187414) (lf 7379562415175108132908) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399583387) (lf 81373255860236) (lf 103916399583387) (lf 103916399583387)) (node (lf 1080994218402152620) (lf 8781650062872800903194) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3416479)) (node (node (lf 15503581351) (lf 2023438) (lf 15503581351) (lf 15503581351)) (node (lf 35738221944865) (lf 1062926485121859596) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547829) (lf 999889283538681892) (lf 16443547829) (lf 16443547829)) (lf 837764098019508268))))) (node (node (node (node (node (lf 286725) (lf 1144008872681259052) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 846775146168942612) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 8707854071681992327180) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2040055) (lf 8191345250811324891172) (lf 2040055) (lf 2040055))) (node (node (lf 1155211) (lf 810742500590780460) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 1112519964609069148) (lf 103915728511117) (lf 103915728511117)) (node (lf 131955221397648) (lf 720910) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105473) (lf 8781650074967428808752) (lf 2105473) (lf 2105473))) (node (node (lf 48930482233353) (lf 9298059816646293913624) (lf 48930482233353) (lf 48930482233353)) (node (lf 483379) (lf 765686709349597192) (lf 483379) (lf 483379)) (node (lf 14966972575) (lf 1153002877057957908) (lf 14966972575) (lf 14966972575)) (lf 3424553)) (node (node (lf 1318945) (lf 7084360467899201519662) (lf 1318945) (lf 1318945)) (node (lf 138001260044443) (lf 6051225687487578062860) (lf 138001260044443) (lf 138001260044443)) (node (lf 69826572574823) (lf 9445795899922336022554) (lf 69826572574823) (lf 69826572574823)) (lf 3441023))) (node (node (node (lf 1089541) (lf 1080973871060746312) (lf 1089541) (lf 1089541)) (node (lf 10994520702001000833058) (lf 1112510064977739808) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9445602263833815416992) (lf 999880487445102606) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16980599019) (lf 846770194340085802) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715085) (lf 963875883037933632) (lf 10805715085) (lf 10805715085)) (node (lf 61026184060943) (lf 7305541231908302716936) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416725) (lf 8117261028144852451348) (lf 16443416725) (lf 16443416725)) (node (lf 17249067201) (lf 8781641074365243818044) (lf 17249067201) (lf 17249067201))) (node (node (lf 10404224882845128286226) (lf 864786790262095900) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002857885867424759972) (lf 8781496930589865377800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15369789603) (lf 6936696432321592819738) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 10805780625) (lf 9372062999808240975958) (lf 10805780625) (lf 10805780625)) (node (lf 68723839311925) (lf 8707583855704349605900) (lf 68723839311925) (lf 68723839311925)) (node (lf 1974385) (lf 8191147090228696973344) (lf 1974385) (lf 1974385)) (lf 138548129915004))) (node (node (node (lf 1351813) (lf 783709907710230552) (lf 1351813) (lf 1351813)) (node (lf 33538393350187) (lf 93466475036714) (lf 33538393350187) (lf 33538393350187)) (node (lf 1035941177416278150) (lf 87966836064270) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 114852675792889672658288700) (lf 8707854088174666743850) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 1144052853481914492) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 5682263782215928414216) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865737) (lf 738671708655091732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 130855172161606) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069845) (lf 1135012667535654940) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023591) (lf 9445723832432693313544) (lf 2023591) (lf 2023591)) (node (lf 131407143526599) (lf 8117360110635189665818) (lf 131407143526599) (lf 131407143526599)) (lf 3178841)) (node (node (lf 88255274414894044026257412) (lf 16577003528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100906021037) (lf 93467883945996) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153054011731837104) (lf 120957017227296) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 102263909990428))) (node (node (node (lf 9740205152082650513412) (lf 117657408552988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 1112511167039520838) (lf 59927477723173) (lf 59927477723173)) (node (lf 761869) (lf 846773490995822606) (lf 761869) (lf 761869)) (node (lf 9445872513899808129212) (lf 8117459201921619902512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 954862087250813060) (lf 7084261376612771282968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106114751766697) (lf 8707556831907562078216) (lf 106114751766697) (lf 106114751766697)) (node (lf 1567320846287667228) (lf 846758099712180244) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3162395) (lf 1153052355081388120) (lf 3162395) (lf 3162395))) (node (node (lf 52229017165851) (lf 9371909846634584522782) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 1062926485121253388) (lf 16711622825) (lf 16711622825)) (node (lf 1941613) (lf 999883785980543002) (lf 1941613) (lf 1941613)) (lf 3342703)) (node (node (lf 8412526040113556504708) (lf 12013633548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575611) (lf 8781496932788888633356) (lf 12953575611) (lf 12953575611)) (node (lf 9224480056518695862450) (lf 96768029491236) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 900806796221415454)))) (node (node (node (node (lf 1161947396767268868) (lf 1135002772938129454) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 97318121808009) (lf 1062947928283119636) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228420168508112928) (lf 8707863078881247084556) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13872528070710259515448) (lf 122056797306916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1206988891270258692) (lf 1135001673762045996) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130304812884133) (lf 1112518865231642718) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 999920069864292366) (lf 14698602707) (lf 14698602707)) (node (lf 70927023808625) (lf 140749300564016) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88520954929289) (lf 783713199668314140) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 8707628889501600137224) (lf 1466531) (lf 1466531)) (node (lf 17248805085) (lf 8781641052375011262484) (lf 17248805085) (lf 17248805085)) (lf 3195179)) (node (node (lf 35736342732825) (lf 9297996781644673400884) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224218816401005428890) (lf 693631314334793740) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1648386740367253550) (lf 738678305724858400) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 86871083409438))) (node (node (node (lf 1409392645) (lf 1080981567642140758) (lf 1409392645) (lf 1409392645)) (node (lf 1342104577880973346) (lf 1153019921635999776) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 15302557896) (lf 738675003700232206) (lf 15302557896) (lf 15302557896)) (node (lf 17114816731) (lf 891806190613872682) (lf 17114816731) (lf 17114816731))) (node (node (lf 11879456905) (lf 1144019868133081152) (lf 11879456905) (lf 11879456905)) (node (lf 131403519221931) (lf 8707493781512778776584) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609976631495) (lf 8781343814799604269076) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018097) (lf 990900775847395398) (lf 17249018097) (lf 17249018097))) (node (node (lf 1270046982769172498) (lf 900818886352863260) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 93696104730989123072213014) (lf 8707754990291166740488) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1053968771944571042) (lf 8707583863400931000346) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3277117)) (node (node (lf 2885984291) (lf 9372081032898448162936) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 7305649320498383061004) (lf 68723570810925) (lf 68723570810925)) (node (lf 70926084186161) (lf 846764696781946912) (lf 70926084186161) (lf 70926084186161)) (lf 774702708119928856))) (node (node (node (lf 4764852231) (lf 954846693550620696) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 1112519961253625898) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646791) (lf 1071944679626637326) (lf 1646791) (lf 1646791)) (node (lf 139105067180221) (lf 8781650071668893925418) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83418980732527781374738436) (lf 810731499300290584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 666607517547266056) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967087323) (lf 765693306419363860) (lf 14967087323) (lf 14967087323)) (node (lf 3293453) (lf 999920069864292440) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1144046255204073500) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543157) (lf 129751499767816) (lf 4362543157) (lf 4362543157)) (node (lf 1108012517094375590) (lf 9445525683944693301274) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293533)) (node (node (lf 99517413499043) (lf 806234502648332300) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 7305703363693911605260) (lf 139100905971885) (lf 139100905971885)) (node (lf 2007251) (lf 130852622024736) (lf 2007251) (lf 2007251)) (lf 117657073008668))) (node (node (node (lf 92918464454791) (lf 783713206245113886) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915728511147) (lf 122053777408088) (lf 103915728511147) (lf 103915728511147)) (node (lf 1958095) (lf 11811553294) (lf 1958095) (lf 1958095)) (node (lf 70927023726687) (lf 990888681219489840) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10268893319) (lf 9150296712871999160344) (lf 10268893319) (lf 10268893319)) (node (lf 132503030833297) (lf 8191075019440519381000) (lf 132503030833297) (lf 132503030833297)) (node (lf 138553297944788) (lf 8781496937186935144468) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293467) (lf 129757136912476) (lf 3293467) (lf 3293467))) (node (node (lf 52228882915343) (lf 7379481350381815316524) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064422427) (lf 6051198665889813790732) (lf 33539064422427) (lf 33539064422427)) (node (lf 132507057873069) (lf 1153006175592841242) (lf 132507057873069) (lf 132507057873069)) (lf 3252619)) (node (node (lf 11342766243) (lf 98417028366350) (lf 11342766243) (lf 11342766243)) (node (lf 12819325103) (lf 108861046964236) (lf 12819325103) (lf 12819325103)) (node (lf 16712114405) (lf 103365099356196) (lf 16712114405) (lf 16712114405)) (lf 1116979578335592478)))) (node (node (node (node (lf 1335429) (lf 1135009370007896122) (lf 1335429) (lf 1335429)) (node (lf 828759099802173604) (lf 1112511164086730778) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 106115557105825) (lf 140746884644876) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153058410315284664) (lf 130852890460196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1215997190170861574) (lf 900815592649981998) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8707709976289488486564) (lf 15973376110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 1071978764487606286) (lf 1744981) (lf 1744981)) (node (lf 70926889590849) (lf 8781541995173441486908) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 101715631349897) (lf 963857187447488540) (lf 101715631349897) (lf 101715631349897)) (node (lf 93091568025198314593337364) (lf 8191147077034557440008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17248805025) (lf 8781650059574266019860) (lf 17248805025) (lf 17248805025)) (lf 3326251)) (node (node (lf 1297071879269629976) (lf 9371909865326282195008) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738222026797) (lf 8781343810401557757964) (lf 35738222026797) (lf 35738222026797)) (node (lf 140203773485287) (lf 6936741471616401489952) (lf 140203773485287) (lf 140203773485287)) (lf 102264246198330))) (node (node (node (lf 10000343173) (lf 1135039056821846128) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 90167940153380) (lf 129205167022243) (lf 129205167022243)) (node (lf 15302557828) (lf 990876586591076366) (lf 15302557828) (lf 15302557828)) (node (lf 9372081034554964132026) (lf 990885382684606506) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1812111379) (lf 1117002668415320136) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969082534) (lf 693629111150690312) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1108003719927611542) (lf 7305631310497920057364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 8191345269503022563398) (lf 3227907) (lf 3227907))) (node (node (lf 981886983751221386) (lf 1116991671687872540) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515671) (lf 9127526408) (lf 1515671) (lf 1515671)) (node (lf 15369789605) (lf 6494019610548032061466) (lf 15369789605) (lf 15369789605)) (lf 3408193)) (node (node (lf 15235063971) (lf 1112473779482869768) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899919622172) (lf 90169349013516) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16175194349) (lf 108862389141536) (lf 16175194349) (lf 16175194349)) (lf 1080947482781679640))) (node (node (node (lf 13355901063) (lf 1116976280136253464) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 12013928496) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794255) (lf 846766893925957646) (lf 1794255) (lf 1794255)) (node (lf 141304224653501) (lf 9445795908718429044778) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 117110136283283) (lf 963853888912588824) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333661736) (lf 8707529810309797806088) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967070931) (lf 6936768486617095995412) (lf 14967070931) (lf 14967070931)) (node (lf 3260687) (lf 1153042459476590680) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521677) (lf 6641584558137745408030) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 9445795890026731372552) (lf 12953526453) (lf 12953526453)) (node (lf 16846266603) (lf 8781496940485470027802) (lf 16846266603) (lf 16846266603)) (lf 3244383)) (node (node (lf 125906229469349) (lf 1112485874379390988) (lf 125906229469349) (lf 125906229469349)) (node (lf 1135012671898730668) (lf 96766418878476) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2023635) (lf 8191120070829955956772) (lf 2023635) (lf 2023635)) (lf 136348770959388))) (node (node (node (lf 110511187435657) (lf 963857191340261406) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 135805524607064) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695945) (lf 990895278289027086) (lf 1695945) (lf 1695945)) (node (lf 141304358985919) (lf 1071953475720118320) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10671546503) (lf 9150359763266782461976) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607889) (lf 6936714436824497684488) (lf 132504104607889) (lf 132504104607889)) (node (lf 192422991355934) (lf 8707754996888236507156) (lf 192422991355934) (lf 192422991355934)) (node (lf 3244321) (lf 129757271130206) (lf 3244321) (lf 3244321))) (node (node (lf 122608365609119) (lf 9297969755648862617644) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559979) (lf 666609716570521612) (lf 105016045559979) (lf 105016045559979)) (node (lf 132507057823917) (lf 8781641055673546145818) (lf 132507057823917) (lf 132507057823917)) (lf 3187075)) (node (node (lf 11745419427) (lf 122057803939854) (lf 11745419427) (lf 11745419427)) (node (lf 17114325167) (lf 990868890010189836) (lf 17114325167) (lf 17114325167)) (node (lf 16980549845) (lf 108862657576996) (lf 16980549845) (lf 16980549845)) (lf 864783496760524840)))) (node (node (node (node (lf 1204363) (lf 1116998270033264704) (lf 1204363) (lf 1204363)) (node (lf 828759099802157192) (lf 87966836219936) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 9445602264933595545776) (lf 693635708220506126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056315) (lf 792726998811541546) (lf 2056315) (lf 2056315))) (node (node (lf 1215997190170861574) (lf 864790094165835828) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8707709976289488437388) (lf 5903588682303826657288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916693) (lf 17180917774) (lf 14295916693) (lf 14295916693)) (node (lf 17249067261) (lf 1062952873400926268) (lf 17249067261) (lf 17249067261))) (node (node (lf 828750302635278472) (lf 864783491727163420) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103915996881045) (lf 7305757404690416893960) (lf 103915996881045) (lf 103915996881045)) (node (lf 2105505) (lf 140747421515796) (lf 2105505) (lf 2105505)) (lf 3260721)) (node (node (lf 10805829785) (lf 9298276011418640646208) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860085) (lf 720652912099065868) (lf 68723570860085) (lf 68723570860085)) (node (lf 8855513644349823500462) (lf 9445498665645463912480) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 117657408987222))) (node (node (node (lf 11074117765) (lf 1144052853146370172) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 1062947929356861476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1468229558448218118) (lf 738678302235164686) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 70926889492541) (lf 1071950177185234986) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161191059) (lf 1135039057157390448) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664260774) (lf 74772696383496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882133) (lf 87970862596116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 122059079008326) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477275) (lf 900825483422728220) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 8191345235418162102280) (lf 1564839) (lf 1564839)) (node (lf 16443547813) (lf 93468823470106) (lf 16443547813) (lf 16443547813)) (lf 3162439)) (node (node (lf 1351717) (lf 135798813556744) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 6936741460621285212172) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248952557) (lf 10738139168) (lf 17248952557) (lf 17248952557)) (lf 86870746972188))) (node (node (node (lf 22541666164743) (lf 98965710602268) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538393350157) (lf 1112510066856788028) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794187) (lf 1071946878649925646) (lf 1794187) (lf 1794187)) (node (lf 139104127525053) (lf 8191201142220318539824) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 954846693886673028) (lf 1143997876691763224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318524493969) (lf 693629115311538184) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846119067) (lf 8191147083631627206676) (lf 16846119067) (lf 16846119067)) (node (lf 3195157) (lf 15838576728) (lf 3195157) (lf 3195157))) (node (node (lf 51131384569877) (lf 7084333437505344225310) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526441) (lf 792710503452491788) (lf 12953526441) (lf 12953526441)) (node (lf 16040943787) (lf 108861986488346) (lf 16040943787) (lf 16040943787)) (lf 3457383)) (node (node (lf 6641602578041397330052) (lf 1112497969007476748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 846753701665669132) (lf 4362592303) (lf 4362592303)) (node (lf 2056371) (lf 7305703376888051138596) (lf 2056371) (lf 2056371)) (lf 783713205909569566))) (node (node (node (lf 7379454313395251101828) (lf 783718703803252776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125901) (lf 16577691740) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974473) (lf 13288128526) (lf 1974473) (lf 1974473)) (node (lf 9445881521099734106302) (lf 8781641067768174051376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1253401) (lf 7379481339386699038744) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 8707601867903835865096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070879) (lf 999880487445659668) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 140753327095916) (lf 3195173) (lf 3195173))) (node (node (lf 999887088878043286) (lf 7822284272944942678060) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 138001394393259) (lf 8707529812508821061644) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135039063399415980) (lf 129752707727386) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539325)) (node (node (lf 15503515783) (lf 130853897093134) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 1071933684510818316) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443416757) (lf 11006574628) (lf 16443416757) (lf 16443416757)) (lf 864785695783780396))))) (node (node (node (node (node (lf 155655) (lf 864786795295408174) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 1112497969544347668) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241696) (lf 8781641047976964751372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2089207) (lf 120957285662756) (lf 2089207) (lf 2089207))) (node (node (lf 1269899) (lf 864785696119324716) (lf 1269899) (lf 1269899)) (node (lf 130304812916909) (lf 1153057309057876060) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430150867) (lf 129749620555790) (lf 14430150867) (lf 14430150867)) (node (lf 70927023841401) (lf 9445732861622180626480) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 84628054252200188107210760) (lf 9371846792941266337816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 417827) (lf 8117333079141820743688) (lf 417827) (lf 417827)) (node (lf 17114587295) (lf 8191345242015231868948) (lf 17114587295) (lf 17114587295)) (lf 3457321)) (node (node (lf 18144022470681) (lf 7084387489496965791790) (lf 18144022470681) (lf 18144022470681)) (node (lf 7010609527555859234970) (lf 6493947545257412608012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 62129856897071) (lf 9445804907121590779930) (lf 62129856897071) (lf 62129856897071)) (lf 3473791))) (node (node (node (lf 872488965) (lf 1117002668079775816) (lf 872488965) (lf 872488965)) (node (lf 1342097980676988962) (lf 12013797408) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 15369674953) (lf 9932275726) (lf 15369674953) (lf 15369674953)) (node (lf 16980599003) (lf 103365502009386) (lf 16980599003) (lf 16980599003))) (node (node (lf 11879456909) (lf 1080969473349779520) (lf 11879456909) (lf 11879456909)) (node (lf 61026049810447) (lf 630578720528236552) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364884) (lf 8191048004439824875540) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249050873) (lf 122058407919676) (lf 17249050873) (lf 17249050873))) (node (node (lf 1270031589472165906) (lf 1080959575597105180) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9002857885867424759956) (lf 8117459179931387346952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15772475619) (lf 720660608680460314) (lf 15772475619) (lf 15772475619)) (lf 3473719)) (node (node (lf 12953329817) (lf 9298276037806919712880) (lf 12953329817) (lf 12953329817)) (node (lf 68723839311917) (lf 6272631652368769122316) (lf 68723839311917) (lf 68723839311917)) (node (lf 70926084202605) (lf 96767761055776) (lf 70926084202605) (lf 70926084202605)) (lf 139647641542782))) (node (node (node (lf 1105927) (lf 810731505474502680) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1112510065648828458) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035945575462789254) (lf 990879885126008846) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 114852675792886373586534460) (lf 8781641064469639168042) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29138736029715) (lf 711652306021744664) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605737) (lf 6493920521460625080328) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 90169885884436) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 140750776959046) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025421) (lf 1080973869248479260) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023575) (lf 122054918258696) (lf 2023575) (lf 2023575)) (node (lf 131407143297191) (lf 8191147086930162090010) (lf 131407143297191) (lf 131407143297191)) (lf 3178845)) (node (node (lf 88255274414894044227608580) (lf 1071955126732570632) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557138605) (lf 8707628891700623392780) (lf 106115557138605) (lf 106115557138605)) (node (lf 2023669) (lf 8707854082677108604960) (lf 2023669) (lf 2023669)) (lf 105562444922908))) (node (node (node (lf 9740205152083657170950) (lf 136349106503708) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926403915789) (lf 13289021510) (lf 59926403915789) (lf 59926403915789)) (node (lf 892941) (lf 96762929217550) (lf 892941) (lf 892941)) (node (lf 9335178535360133824700) (lf 8191246178216592326704) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080579607) (lf 7379409281792660979736) (lf 2080579607) (lf 2080579607)) (node (lf 97318390276241) (lf 8781343808202534502408) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853205) (lf 8117414150532183326740) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 122060555403356) (lf 3195163) (lf 3195163))) (node (node (lf 34636831121423) (lf 6420241649148895789096) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 1152998479010840588) (lf 16711622809) (lf 16711622809)) (node (lf 68727060930661) (lf 10335485978) (lf 68727060930661) (lf 68727060930661)) (lf 3457393)) (node (node (lf 8412526040113757855876) (lf 16577036300) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575599) (lf 891789697939456012) (lf 12953575599) (lf 12953575599)) (node (lf 8389599349) (lf 8707655926492527198244) (lf 8389599349) (lf 8389599349)) (lf 954849991749959710)))) (node (node (node (node (lf 1106053) (lf 1144009972192886830) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 1153019920830693396) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691323553) (lf 8781650055176219508748) (lf 106115691323553) (lf 106115691323553)) (node (lf 113643749955258445950812216) (lf 8707863092075386617892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 79174300680324) (lf 810743600102408238) (lf 79174300680324) (lf 79174300680324)) (node (lf 130303739076749) (lf 1112519964743286878) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 14764703758) (lf 14430134419) (lf 14430134419)) (node (lf 70927023808577) (lf 891816086218522684) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88520954912905) (lf 810734797835190300) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 8781415865796572561416) (lf 1466515) (lf 1466515)) (node (lf 14967087265) (lf 9445723839029763080212) (lf 14967087265) (lf 14967087265)) (lf 3244331)) (node (node (lf 10625612834976808796184) (lf 9298023803242437673012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9224227823600260169882) (lf 8117261023746805940236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132507192090855) (lf 8117306070738196004896) (lf 132507192090855) (lf 132507192090855)) (lf 92368641548328))) (node (node (node (lf 2483134469) (lf 1117010364661170262) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 806237802793877540) (lf 102816082665643) (lf 102816082665643)) (node (lf 14228717700) (lf 792718200033984526) (lf 14228717700) (lf 14228717700)) (node (lf 17114816699) (lf 8117459198623085019178) (lf 17114816699) (lf 17114816699))) (node (node (lf 11879587985) (lf 963880281084444744) (lf 11879587985) (lf 11879587985)) (node (lf 131404458762415) (lf 8781280757807751200776) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211661586583) (lf 9445426601454356086804) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018049) (lf 13288276038) (lf 17249018049) (lf 17249018049))) (node (node (lf 837756402512576650) (lf 963869282075574300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1515699) (lf 8781541966586139164680) (lf 1515699) (lf 1515699)) (node (lf 1876069) (lf 738675007189975066) (lf 1876069) (lf 1876069)) (lf 3309885)) (node (node (lf 6644129827) (lf 1112466082901360648) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810909) (lf 738667310608580620) (lf 68723570810909) (lf 68723570810909)) (node (lf 13577380161132323242032) (lf 8117414157129253093408) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 837753102903230488))) (node (node (node (lf 10134560903) (lf 963853892805378072) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1112492473865175088) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512009) (lf 1153009474127265806) (lf 13490512009) (lf 13490512009)) (node (lf 139105067049149) (lf 129753781469226) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 83418980840616371656237074) (lf 864774695634042904) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11215908654132681343016) (lf 8117233999950018412552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832853203) (lf 93468420816916) (lf 14832853203) (lf 14832853203)) (node (lf 3162383) (lf 14764703832) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477269) (lf 1135043453861691420) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543129) (lf 130851011411976) (lf 4362543129) (lf 4362543129)) (node (lf 1108016365720617126) (lf 846761398247063578) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342685)) (node (node (lf 125906229436579) (lf 1112479277309526028) (lf 125906229436579) (lf 125906229436579)) (node (lf 864795044787683500) (lf 792710506137124876) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 2007219) (lf 6494019616045590200356) (lf 2007219) (lf 2007219)) (lf 125353654517788))) (node (node (node (lf 92919001325703) (lf 864777999537930270) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390292621) (lf 1466456) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1071953475719790606) (lf 14966972615) (lf 14966972615)) (node (lf 115457138711704186634747966) (lf 999895880608448560) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14429659287) (lf 6420241640352802766872) (lf 14429659287) (lf 14429659287)) (node (lf 106114751733905) (lf 87970057289736) (lf 106114751733905) (lf 106114751733905)) (node (lf 1826911) (lf 8117459186528457113620) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 130856648556636) (lf 3326235) (lf 3326235))) (node (node (lf 88521357615255) (lf 9150368781461153497132) (lf 88521357615255) (lf 88521357615255)) (node (lf 67623924883483) (lf 6493920523659648335884) (lf 67623924883483) (lf 67623924883483)) (node (lf 139104127639781) (lf 8191345245313766752282) (lf 139104127639781) (lf 139104127639781)) (lf 3375481)) (node (node (lf 11745435815) (lf 135800423710734) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 8707754992490189996044) (lf 12819325087) (lf 12819325087)) (node (lf 16712114389) (lf 8707709969688055742500) (lf 16712114389) (lf 16712114389)) (lf 1134993976845107230)))) (node (node (node (node (lf 1138823) (lf 900825487919087680) (lf 1138823) (lf 1138823)) (node (lf 792726454291169416) (lf 806237802525442080) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 141300197728417) (lf 8781713105571002810380) (lf 141300197728417) (lf 141300197728417)) (node (lf 1153058410315284664) (lf 140748495257636) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 148436083138566) (lf 963865987433283630) (lf 148436083138566) (lf 148436083138566)) (node (lf 8707655931444491223180) (lf 16577839214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133264076821) (lf 1153043558988234766) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926889525313) (lf 990895278289256508) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 720660063086346376) (lf 1035914782559158300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916265447589) (lf 96766150443016) (lf 103916265447589) (lf 103916265447589)) (node (lf 2105565) (lf 9445732846229017837588) (lf 2105565) (lf 2105565)) (lf 3178801)) (node (node (lf 1297071879269613592) (lf 9150666030031676768320) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 68723839311931) (lf 9445426597056309575692) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407411994799) (lf 765699903489130528) (lf 131407411994799) (lf 131407411994799)) (lf 105562781081664))) (node (node (node (lf 11074084997) (lf 1144046256076603504) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 135800692604964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630279) (lf 10334978062) (lf 1630279) (lf 1630279)) (node (lf 2072701) (lf 999892582073565226) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 1144024266179592264) (lf 1812127763) (lf 1812127763)) (node (lf 1071953480082866342) (lf 720650709317566472) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1108007568553853078) (lf 720657310145576980) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3318163) (lf 120959567364166) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1135006070465789980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564851) (lf 1062924286098604040) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 7305676349792728727578) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 11476983971) (lf 1112485874110955528) (lf 11476983971) (lf 11476983971)) (node (lf 95509714816837451367415836) (lf 8707601870102859120652) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132507192107185) (lf 8707755003485306273824) (lf 132507192107185) (lf 132507192107185)) (lf 1116976279800709144))) (node (node (node (lf 13356032135) (lf 1134990678645768216) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 103366106218556) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925327) (lf 90165859352590) (lf 1925327) (lf 1925327)) (node (lf 139104664527069) (lf 9445804915917683802154) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516071190661) (lf 1035911484024258584) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526737) (lf 8781316786604770230280) (lf 97318524526737) (lf 97318524526737)) (node (lf 16846151899) (lf 7305703368091958116372) (lf 16846151899) (lf 16846151899)) (node (lf 3293455) (lf 14898937944) (lf 3293455) (lf 3293455))) (node (node (lf 51131384602653) (lf 7084306415907579953182) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 9445804897225986129928) (lf 12416622761) (lf 12416622761)) (node (lf 15906726059) (lf 891797394520850458) (lf 15906726059) (lf 15906726059)) (lf 3277151)) (node (node (lf 125905424130181) (lf 846775145632071692) (lf 125905424130181) (lf 125905424130181)) (node (lf 1135011022429913260) (lf 8707655913298387664908) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2023603) (lf 93469494558756) (lf 2023603) (lf 2023603)) (lf 138547794247708))) (node (node (node (lf 110512261177481) (lf 1080950781652107294) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 140749501890648) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893181585) (lf 12616957966) (lf 13893181585) (lf 13893181585)) (node (lf 141304358887647) (lf 8191345257408394657840) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429708439) (lf 9297933715856727310360) (lf 14429708439) (lf 14429708439)) (node (lf 7084346957107568115856) (lf 738665111585325064) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1576329145188270110) (lf 8781541973183208931348) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3277089) (lf 130856782774366) (lf 3277089) (lf 3277089))) (node (node (lf 122606218076311) (lf 7084387488397454164012) (lf 122606218076311) (lf 122606218076311)) (node (lf 105016045559963) (lf 8117234002149041668108) (lf 105016045559963) (lf 105016045559963)) (node (lf 139104127590573) (lf 122056126218266) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)) (node (node (lf 15503515811) (lf 135804584968206) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 999876089399148556) (lf 17114325151) (lf 17114325151)) (node (lf 16980549813) (lf 8707755005684329529380) (lf 16980549813) (lf 16980549813)) (lf 1080956278874701864)))) (node (node (node (node (lf 1335435) (lf 1135012668542779456) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 98417028825120) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545760) (lf 720657306387382286) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523849851) (lf 8117360119431282688042) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520417976457) (lf 1135006071808557108) (lf 88520417976457) (lf 88520417976457)) (node (lf 1433647) (lf 6051162634893771505672) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 5903651739295679725588) (lf 16443482325) (lf 16443482325)) (node (lf 141304359002305) (lf 1071960072789884988) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 828750302635262088) (lf 1080956277062172700) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 134702859460773) (lf 846751502642413576) (lf 134702859460773) (lf 134702859460773)) (node (lf 140752388325536) (lf 8781713109969049321492) (lf 140752388325536) (lf 140752388325536)) (lf 3309873)) (node (node (lf 10805829777) (lf 9372062987713613070400) (lf 10805829777) (lf 10805829777)) (node (lf 68723570860077) (lf 8117288045344570212364) (lf 68723570860077) (lf 68723570860077)) (node (lf 9372026984762365821102) (lf 6936768493214165762080) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 125353990381668))) (node (node (node (lf 1155205) (lf 83572547616792) (lf 1155205) (lf 1155205)) (node (lf 8633913991695749628042) (lf 846775147645337642) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 127008023044231) (lf 765699900402040846) (lf 127008023044231) (lf 127008023044231)) (node (lf 70926889361469) (lf 1153014971685863466) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10403111059) (lf 1144046256412147824) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 999873890375286792) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 8707583860102396117012) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 8707863110767084290118) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521691) (lf 963875879145439260) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564823) (lf 120955406614536) (lf 1564823) (lf 1564823)) (node (lf 1099008066820260004) (lf 8781415875692177211418) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227975)) (node (node (lf 29140078370853) (lf 990890333439754248) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472891) (lf 7305676342096147333132) (lf 139101174472891) (lf 139101174472891)) (node (lf 141303419347121) (lf 1062937480238137376) (lf 141303419347121) (lf 141303419347121)) (lf 92368305192988))) (node (node (node (lf 40134926082057) (lf 105562780467228) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477755949) (lf 12617932860) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925259) (lf 93464394285070) (lf 1925259) (lf 1925259)) (node (lf 9445872513900345131228) (lf 103365904662576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 954862087250813074) (lf 6198817661073102192664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 132503030849705) (lf 8117261021547782684680) (lf 132503030849705) (lf 132503030849705)) (node (lf 9224371956933029675162) (lf 96766955749396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 15972810840) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569869) (lf 8855220868584682405918) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 891789696731037708) (lf 12953526425) (lf 12953526425)) (node (lf 15772442795) (lf 8707755000186771390490) (lf 15772442795) (lf 15772442795)) (lf 3195245)) (node (node (lf 8412526040113757855906) (lf 1112510063635562508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 8117414146134136815628) (lf 4362592287) (lf 4362592287)) (node (lf 1859795) (lf 792723700276658212) (lf 1859795) (lf 1859795)) (lf 810734803673841694))) (node (node (node (lf 7379454317793297612932) (lf 864783497096069160) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915728511141) (lf 1062970470351863900) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646737) (lf 1071965570347876366) (lf 1646737) (lf 1646737)) (node (lf 9445881521099733975230) (lf 9445723854422925869104) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143619751945) (lf 7895990173451506008088) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497287824) (lf 8781388844198808289288) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 17114587351) (lf 9932832788) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 9445804952201567518828) (lf 3227941) (lf 3227941))) (node (node (lf 999903581619609754) (lf 7896071249239915102252) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 138001394393243) (lf 8781316788803793485836) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135037413930598572) (lf 130852219371546) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359103)) (node (node (lf 1384489) (lf 135805658841102) (lf 1384489) (lf 1384489)) (node (lf 70922862567457) (lf 1152998479011446796) (lf 70922862567457) (lf 70922862567457)) (node (lf 991351) (lf 1062939679261392932) (lf 991351) (lf 991351)) (lf 900814492802809900))))))
set_option maxRecDepth 524288 in
private def p27002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c3cc81851f4a120c801cfd10f2d1e660c284831f4a181c1a6878d0f4a30bc7fc84ff1e4a120c3d1848308fa1e7425f87989e4b0d9c792500188a211127ffc08500ea02c27afce2118da0a9c745461b8112387463382a71ce90d367af861b185e0d347fec50b1fba1f1a7fcc08718ce058c6a14f5f8c3630bc7af850b1fb93fce3d186870f4d3d7e7fc8ff3030a108c1f583411ebd3fee29d857e9ebf2f643ec86871ebe1f527fcc61b185e3fde1ae835f030a142c7ee878b1feb02140088017016211fc03f461b9fe62f6430d834d030a1f8c3c684830fd61a2434987f10fda0fac1b084229f4f02241f38fa69fe7186c7f8c5110a2e30bc3de8fdd810e02147ee8b8702aa35121b9c30506e5186e0c2808702fa14440c28fef1f4a0d345ec8e7f10421a1c40e86050c353fbe0438fe7866a0cc40bd4e7f810e3f9a1a6c185069a2f6434b868b1cfe3e9441b81851f4a120c3d34e7f869a2f6434b8e7f0fd6120c3c6434d9cfe061404386850a2205f47f687710fe23fbc1a6840507521ef21a6c0870a2205f41a68351069e1f7c3f687ab0be23d3a7f7c61f0c02021c0c2851102fa3fb434283f901121ccc3c0877f0cde160c15b87dd0b121fac2418ba08ee33fb434283150d421f843f683970bfe0d442f384050e6e1dcc3b8860c9fdb0f6c1f087e1062a1fc27eec13b027e2f4273fcc2f0a2206245ec86970d161a5473f8e8789061f4a73fc1611fa21e9c3d186071ea130be0438c2f1a8e058c6354c2f810e05940b48c2e9b5718147a94d4d82da049a638c33f08452f660438d4d010a2f647ee8e7f18e204ec28c8daa98e3021c6a68c711fba39fc7438fed1fde142c0be87bc9fdf067c3de4e8782c605b46d5850f1d0d3fb63c580871a9a02145ec813b029236ac28c8e7e9fd705243c54fe982c604ec3de4fe787d2108c19a817a9fcb121c25a4fe387e60ad47f0c34302f53f7e39f876d0da53f76042846517b13f6e04b8007024d3f6636b809a9f3702247cd4fd78e721cec3be4fd18f1a062c3c44c9f87e60ad2402cfd110092e863c58c9f0f192d6e043808517422e0c0b68b5a9fab022404383c31ee12b660a48ad89fa71e5c3d1868f0f4d3f463fe868f10053f3e0ea857a9f9b1f5434687d89f972dfc7e4c13b1959185630286149f8f18147924fc58be615cc32f4fc387d2108a7e0c5db0cc53efe1fa859c9f7b05745c74fa38d2a203218ac3f11f450c0e18183149f771e5c34c87a09f73181c311867a993f06243cb4c1d810e021464f8c1d16f204ec6534c1d810e05a40b28c1c9f6f1f1c34c87d29f6b03243ef4fb386120f241aa85f7064d3ec600e801101b93ebe3f186990fd5327e0438c1f197605b464f4fad9f5a1a54349881a9f5b20d434c881e9f5706140c58fa50fdd1da63d286950f2d1c1e3b4870685b3022416c8f9a9f531a4c3d24fa788460ccc15a4fa5810e141c0be4fa38112021c185862f071d3e863eb86930fa53e7e39b87730ee13e762f9866286570c241954f9b8b260ada7c8c089010e0c2c7c84ca186120d54193417f827632820bec17d067e05fa7ccc14517053e5e650814919cd3e56224842e9f2735c4601813b1b893e461f283868ebb1da43ae4f8f8c0a17b47c483330c293e3630285f11f170d6c30a4f898a421532391c62f0cfd1ae635c872306591c163b987048ecf1da43b34f8782aa327a7c2c5fb06513e0e7c186970d1220827c1c81f0d2220f27c0c149027632e27bfc30906490ca6184832880bf017c3c44dcf811202146e78f7d9ef6388c1338bba9ef709341278bd69ef320e441d868b1039386e1348e1a86e30c141b84dcf811202145d4cde7175209546e74f778c4619f215cc01108610ade15b833d05713dd62ab8f73811206cc11c46e18ec21b82334c4d302610c8e18483228ccb19a42e486649ee30c2c314838c9edf182c077848709653db630285ed1ea93dae2ec853e9ed30c2c1c343658c0a0d92333c5f50ccd3c7e1ee840b065a3c7c3994f4f8c0a3d3a212c60903ee14a42a5411f8b92176c2534117823e0cd408b4421884a0cc4210436586ca17bc30c49a986c604741a18218934f0cc419e8218932f265c4d3868b13513d9e01f808e9ecb1a941f5867e9ec302147b04f6386be066c08e4091810a0a3c01e80909ec300ec0474f5f86c2186a7aec03f08613d663028f589eb7021401f80909eb30d9430d4f5781de047210ec1f30a9d085e10b833304393d561b286189ea717bc3094f5186ce186a7a7c3670c313d360fd85210a953d2e2f686129e930214048470b8eea1c2a7a3c2ad0b393d1614080909e87058c7a0c04d012d1c4e24485e48d6f1adc3894f3f803e11b42a884609e7b043c06d47038eb21c0a79dc4d50bc93ce62da85510af53cde78482268e1b1ddc3864f3580920262799c04d1e630a9404c46fb9e221bea797c0991e133c243864f2d89b21182795c01f002a029c13780909e530a8c1134f2786ca3c962f586169e470d8c10a4f2186be108a39ec7750e793c7e3c087229e3b083403e4f1b8e161dd43624f19809a026278bc5b51e2b11b42424f0787ee188c7834f138d8a3c463ba86ce9e1f04341a44f0d8eea1b92785c6e71e131ddc36846ff8eda1bfa783c6070a0e1a7433f41d787e218bc1c541cb8396075c0114f0586be068c08e4f0383e6152a780c0ef0965) (q (ReplayFast.packedGroup 6 0x14346d246a58a2a146c352814918d205b473b46a5810a2d740b68bd28c8f185c34281750a0212ec1d4839104420d34042808907aa0f4c18e82970aca191c32184e10292188435f8b5d0fc205b428a8bd28c2f05d425d822117b2185c3d3812303060c5440888150d2a204a0c1cf790306207c34388208c2f14041d48011003a181430b83210bde038a0c1c68f0d2a20f20bac3a90a020884042834d09761a9435f817503060c840b08825101920767d6881d10721a5c4194829893a1792412c085069a12ec352851d0d7d20365ec86150ed1060e0438011003a0f4c06d83ef0212060a0bac085069a12ec35286bf0a020ea41108087011205d440685cf0b920c841c783d2901b203430cc6050c31205e04b880f80c61b3e36787750d752036042834d09761a9435f8161101a14545ec480d84421da235fcb990292368a352c50b08ba13b428084a302c20884043817d0a36067c5ec86bf03060d041fb86a48d7f2f6411083470c2e1da2280c4bb04420d3422e80850d7e2e644ea8b5d16de05145e884ed0a1e146c5e98bd902da14043b447fb866a0cc40c14501810e17bc30b833506620d6c0c183670a011da63d3819f0ed21e8a3d3c7e30fde1a543f646bf89760d340a4814119b6146465846a58c2e3f4a25dc087010a2e1c25d84651a8912ee043834d0a32348a1d4c34d010e0ea469185190d7d0ea61a6808507522e640a38d9e8753117404287a709da1a941108011003a143c28d8bd909760ea46328a4f1cba33540b684a30ed21e343d1819d0c2e0d6c06d43a98442021c0428089028e274c5ae8bbb17a60db40b687fb07521fbc3da88148ff7021c04487e310221ed61f78386897702143d3850f0d4a08840cf84bb028e2d745e9816d0fc60ea43f744bb88ba06940cf851b17b2143c2768221002200746328a4f1cba33540b680db09461f8c3f786951f161fb2110c4bb035208823d3c7a7029605245e547a797a2051c72d46bf810e02143da46a58282050c5e545019f6a1eaa20bc8170fb9104e3b686be844312ec20b87a50a26088428c81a10a022f6435287a108261a2434987a70f46181c7b285c90c2d1406043850118d2351473b816d0f1914065ec863b0ff620342da85010f2520360438feb1a951fee04482b70b6a3a22110c7a5082e2f6425d845f010e02140088089003a2e1c5ae8bbb0a2614640d381a117a62f440b6863f0c761ef45e58bd7028a2dbc06d83bb078e1f843ed857d044216d43ddc2b70fb91ed66a08b8702be35121d0c3a10f8a0e7c3e043a187420ec43fd44178976105c3d286a59f221e5404381a10f161e341d081231a8112ee22f845901121a943dd87b50d6212ec15b83e70fcf0ad40fd859889770d3462080891b26117c22c859f09751ed6352834d010e348c5ec8e7f0fce108c1f287b50f191f9e35287bb06c23fcc3d247bb862a3e943dd878c8d4b1f9c1f586a508460d7c1ae8ff48fcf120c1a68c410112364c0438d2308be11643f3816d1b4a14445ec8fa70b3e36a4153880f101a1a2440447e7810a0d340438d2317321f9c28585111b4639fc0a487bc8fcf11fc241834d010e05f43f587ef0fe21f943448bd90d5e1fb46d084c9098a12fc3d587e71ede1fa23ddc34d010e348c3dac79502461e2a25dc793054e36a21a6c7b5069a1e9425d87ba902f1f6c11087e089771ed425d834d030a004400e8c2f102e061c7ee87a50f121434275835f0842108c1e4833f01c6046240bc78b0f6b12ec0c287b509061aac5ec8817185e142c7fb8fdd08463f1c40cc7d307d63f3240bc7b50f7712ec0c286ab08420efc1e58fa71cfe021c04280890f7a1f743ed87e104422eec09d8d348f6b1ed41a6850b1fba1f5a3dac34d030a021c0be88248d4f119c74446a38eee1d7a280c0891ebd12ee0c286a31fde021c0be84bb069a1ed428084830a222f643538fc70f7620dc34788328f771a4441446a79f0620d2280c34d0f4a1eec3518087030a05f428087991fde12ec22f8459102e2f6435486a70b3e1e8c3c4879d0f26130c30d48178d0a3f1c7e947bb89761a8c0c2808701d605ec1a687a5068205f43dd8bd90a1a3f743c547bb8d0a3c947e947b5830a1a8c7f7808702fa12ec1a6881f10421eec3d880eb02f60d043cb851117b21ed408c47bb830a1a8c3cc8807010e05f428088190976117c22c8797090611fc2cf88170982186a3ccc08701123f8a351c4bb1fe21a8c3cc47b58906206c346881d1e4a20aa351cbd9069a117422c86a3031630bc284860b0f6a20f43dd87a709063c9441b88298d3220ea3dac60b0d1e1a4441484830f6a20d479288329053182c7e887a31e4a1e92351c7f10fde1a3c34887ed0fd6181479284831fa112ee1a684bb0d461a74416881e8d4706147d284bb200612ec1a6847f10521a8c416cfab0f711a8e25d847f105206147fa8bd90d46181c4168faf1e4e1fb2416c18b03121ea2415cf531f6120a625d87b10fc6205c6178ff909fe130440c44bb830a3e941a684bb0d3a1444412cc2f0fdd12ee0c28fa50d46181c1a68bd9104a1fbc7d68c2f10721e9427f83670c2e3ffc7fc88310bde20a425d882a904b2f640c28fa50d46181c79288251f5e1fb2412cffd0d4606246178ff909fe20944178699105920960c287d50d323eec25f8fff10493ff60c28fa50f331f8c7fe8c2e8d47) (ReplayFast.packedGroup 6 0x40ce2fd832aa06302d40a08d4ca05f10f414f85410b3940b61268f62a057021c2698460a05312ac21d4f63835a3d8a813c83b0bca155423050259ece408e3678060a04302f42494fdf8a762f62072c43d1fbe3c6206fc0e50026037a80fc4d109a60e2a80ec55704e208e280dc5310a6e109c41d856f89da15bc230501989b6179280bc1411f593c3e2a882831e1d40563a984f29e2702347898f189fc700e47f14f1b805e06b40468f1b1e513f761508fff0da21b1c3868fdd0119404e362808ca02309f47ad500f86ae0c9a806c3570bfa0c9a805c2891eb540262d286370af1401e02290058a7610d2801cf1301194006290854a9fff0a8478c4ffd854e3cd27fcc48709653c3e2db857a822b04547874ff785560d227fac1b304793fce1f6838a9fe313cc3ab87409fdb17d43314feb8e7a1aea7f2c03b01c5180e01e86029fc7113c029807a9fbb00141134fcd86923eee07880f500453ed678880969f631afc36a80969f5b02d40934f379e6e02727d5c01900f53e9e0d682269a8309bc6a04fa588e63cb27c5c42f1f1317e429f41c78062071c0688f838a5e3e0624a84349ef7014c0114f7981ba17ec0ec83591efd3dde35d873d08751dd61508f2f0ee93dd624a842e9ecf01247984f658d061aca7b1c2a7044d1cd620387290e693d7e02184349eab14d429e85e4821b04341044f45816a04aa418c0bb0261106620784188f77010c25084348ef7012404b477988e2110a3bbc0bb01b91dd615082288ee705b46a6876d800e025a104c20904220d223acc0490d8a3c4404c475181121032338c2431ef5183e0a08f808c0702147a245438c06150a2ffc5ff0c1d18362ff860c8c2317fc30846018c0219c2337c6010cdd1cee18587ba8e63022441847098e761c2235ac7730d691c5639887148ddf1cc437746d98e621b6237ec7770df91cfe3bd87788e531dec394472f8eb21cba006c76d00191c9e3b6873e8e4b1dd43a8432d8e4e0cb235ac7250659003635a800c9ea7021c0be4367891e0d9a7a8c6071eed3d363048f889e97181c7b24669810e19a2302c6051ea13c9e3028f4a9e4b18147aa4f038c123d3210ec609043904ce0438132825f021c0974135810e04d209bc087026d08f6044823c846f022411b467b8c0e19ea1c7c30b071d0e36185838c8d07181c341467d8c0e19f21c4c30b071108ee044823a847f022411f4239811208e2098c0870261024e04280928c27181430946818c0e1a02061c30f01850c9e18483268a9b18242a645498c121522780c6091e05152e304854a8a9f18242a741bb861a06ea047c085011d20363058f008963182c25844b98c1612e2259c60b096512de30584b68e3f022440645d78bae1c7a73fc3df1fd91d8613b8f748eaf1d843ab4233810e008411981349cbb09ac7b94e5b808a127c29e84349b9f11c4230483b89a220ea3b1c7590ec536a6336858c8833106417fc04f1b510abe20782af05fd027e04f8d9e9b5301441a4472181121c826d1c0290206018a6cfc0850066023a041c0851ecd0206040800f0105364e2f986609a8302242ae82ad047130be082819683cf012c61741df83ce00540ef4d358912137a41dc4cf0bc91b9e3bb86e68def20ec37b480d8abe2032692cd55027233b2691ccd517362e2409f8bde99ab335409d81551aa133566d781491a49319635e86c78eee1b1a52dca5b14ba0d22620c1d3042d30be082844b00c52f66022843083af0c2c0eb473381121cca5e5c62d06292eee1af883702392d761f48b5d03012e66082806297072e0c0a9813d02ae2e3a5c1cb9902be052c5c14b99973e051c6944b878c163f921c5c30b07152d7619a841a896b182c25a4a4f8e92063a4eac3fb05a5274e24385e4907b15742cf475f807602ec07142d584020b5238cc75f0eee1c6241dc7610d811b76082819080d31ddc36e406780d2000403348399e0a0d7c41bc33f083520d60758f629067126441246df8eda1b7a418c55f08c120b62b0855f0bc920ae0c786e58dca1dd437846f98e621be2412c4611043156c2ac85e4903f0fec0c948158532248a409c08708c120360dc823e8fd719dc2cf47df810a00f413a80928f7718a41c447b58aba09d47b94781836607723bfc4a101b91df6087807a8ee3114c25d472d8ec21cb23a4c7610ded1c6638c82d28e731ddc3a447338aba1182391c087017619a2390c55d047d1c7e19c85e10a951bae107807e8d7f1d8437546a5807201fa33fc0532001191e187830d0045185e3ac871e8a03007400980928977010c250842e881b155c230440980fa01ec1b18118875300e4218438786c604721b3c0f309650c9630383f10e450c56303867e839b0c2c1e08327064a0e1c02081cd060702ec0114175810e022418587b4822308840428011003a0ea425d850102ea0c641e980db062a044408983671fde02c40c18bd90d4a1e320bac3a9072208841a6808902ea185c3428303081a1f8c3f78fed0fda102439987810efe1ab43b887eb0fe2180430f866f0b0616243dd440d8c2e1a9425d43038c2e05d425d8221081a0c0c35287e2881b185c0ba84bb0d4a1fba181c6170d0a0ea41c8834d06a2103439c873b0efa1cdc3b9872102ea140406284bb0bce0c0c32383150d4a1f7c3f8831d0782187c3ed86430aca373a352c34d010a1a9462086bf02da))) (q (q (ReplayFast.packedGroup 6 0x46963ea87cf0bd21f1c3eb87c507b617fa8bfc0a322fd18163028f59010146168c284f28db31b643ad51a3806e0c5c10781dca34306b4794462789a6189a32dc65b0bc9467e269919e816f02dc0738126a33f0dec099519d835a08aa8cdcf67054a0b428ccc14302c60fec07f919885a3434c168518f807a463a8ccc18f232f41ac3bd5195814a023a8c9c0a51ec1464601e828b1e91463e145809286c70d8c109518d895213ca7d6c1391f591bae01b86eaa317004c09a5189803610942224765806e41821c5c5490a9e176438f8731067a13641c547158e2a1d9233fc4690cfd461e2908548a30b1d6c36c8096a30708dc0108134a303058c094517f80663d228bed0650cda05a436a875709e945ee0b881aaa2f31adc115509782c6425c0c9416f817e05bc098517782ae207a8bac31d03b93dce1398f728363081c0d881dca2e70a342ab915ca2e314e429985e4a2df0d6406c811a92e705a44b9516d86f608ea8b5c2771fe945a62a890ed17961182817c04d1e221cf48178098a16f0a447ad4743a212013485b87428877112c21d5167814e180a21dc04b09563fc421d5165827e049a8b1c03304f23d228b0c1530119457e226842ca2bb06cc1bd823c887b012c21e515b8802065a8acc1b3046d455e226842ea2ab01ec221915381de10228a8c0c10925453e2fa84a6a29b13343a844b988d211ac25c4db382b205346d9514b828e1dca8a4c03f0869451e0d981e4a28b0fac89d51438bea17cc89f51418092368a89fc47f085944f607f8313119944ee1af841ea2730cfc198811ca26f012c814486390ce218c25e8864a26b0bac21050db807210d2866c16d0ef5388e0ac82630119260e27585f50cbd25e625a90cd096525de7aa8975808a10d24b9c04921b6019239fc25104ba386c711469b8e7e1a6a4b8c971130625d41c9897892e325c44bb839d12e525c61cb83a512e1386e12a8e1a975703645d55133814a020a074c0ed01d2008a7f2c4a10086038a407c049101e0262159c309061e3f92158c2b105660d2239fc2610e7d1dce7868f110ee544c62d990f49a9b40fc6a686d100061b1c0464de7805a379a897c049009a2a92896c0f3004544ae18681b9107537be19886189bcf405c0a086bf0d9602325f1c6090c0e168a5d5c5fd06511cfe39f8e6104c6379a39fc25d04b237ba34dcbab17c6095c5db46458092025230fc61f0d36191439f8782a2530b040f48f1e9757098412d825f1755449e22d85b30af1449630486070b31448e0248064a243116c04980150479447e02a8444a23b010406d511b88ba0cec88cc0590c8d445e16990d31e31353681f8f0b1a99445617f807ea2270fec1675111809a10f2887c0f501d601ea050c0330141443633684f4a217105417e51098956441e026843aa20b00fc21751038aae08f2089c1130632036a880c135004208f287fc04b087543f607f8139016a033436d8f11213143ee05d862786f604d2312c6250c4e118287cc199030110ce151822886cb3db41b284329ea3157472e43e587ca0e2a34dc61f0cdd164e34d83f50b263d4287bc5f70c520e2c7b8833107da1d847bf43df87be17fe34a83510bfe3e7c20350f58aa215f2879c623062943c60538f5aa1df003c22250ed899a43ae239846084df09bc7ad50e98c5208f2873c3f70d05428e8518830a1cb04c409a84ed21c70fbc39d50e18076024a827c029209d437e2528828a1bb136441850db9f6a1aea0b9c173106140e62c0857b0c4a40e286cc5550aa6127c24c85e4a1af06b40e150d5a07a1792869cf110e2d434629285210046111c222846f06cd1bae08986eaa19f11bc7b750cd88de1112865c01900fd432626c81808eeb09243ba5085a10a1182863c5510b3d3de601f8f78a18b0e2431884609eef112c7bb50c38a5e3d72860c00700c142fe29085e4a17b135c2b08460a1571b9c38690ab024d42ee26b84d5213942e626b8460a16f1b648324f7981761d7c7bc8092a16b041484a50b388e22092858c2a5013542be2ae8fa4a15b0a8411350ab8016089a854c2a71e3141e60b1804d016a41e2853c0b521014296269818121470fbc09a40a181420a247a44f37854e3cda850c461213f137426d909d8a6214dc2f2509b8052012482786bb1e2241a280ac6e7202942660b1877aa12f41ac04d5095809241ba849c44f097542462558864a11f03dc25b508d8be614fa845c359064d42260d9827703c1421e05d81349eef079c02584ab1eed421609a86310711420e05e84ad0925073e0e78022a1030594093507fa07611821f8c3f10c5e0e2283ec163024e1b940c8507b82c641e67d88126a0ef044c17f507590423e92831c49720c541ce153902d20e33c2404d506f82d24194836c19120d71d2436a506982c6025a833c0b5019941960b48096a0c704040665061836609ac0f0505f8cae128c276505d8aa23e960438fa4a0b7021c2378460a0b306e42965057a0421792787c53b1e1d415629d87baa0a70414828c04900c5413e07f8062a09b08e411e81ef07da0aea825c03f012541261508098818f06b412181c1018e0032823c28f007a024a822c5511b9d410e37086caa0830d6c30a42a9855208e281fc16d0135072604380bb01b60724011503d81b617f406e42db85b606aa81dc5552073154c2f2503781b6037481ac5fd1efd) (ReplayFast.packedGroup 6 0x1e942338c870a760a342bf47a5879a1f023cdc3cd09d90ece3cd80871866022462f836d028e0ecc7ea87c4876714ec22f857f0766048c008801703a21e46229807e87671d640448c5f010e30cc1b9845f157a009c1d98c670f361e4431b87a518e6051c1b6808d0d9a1adc2198c890b6a15f40ec85788f4b117c14684830af91e463cd8abd004e1d640448c5f010e30cc18886cb18e60c741468c2102821f02396c45f0b7a0c82365c14706da02341db872d0d950ece55e80270eb2022462f808718660dcc188879118420c74639814706da0234366872f07660edc31b80af188a0ffc64585c30f4a321c320851719011e9622f82830af91e4655e8027010e30cc0a080b5011a1b2436f80d1092a1e443cdc467190d1e4600890048eb3022462f808718660dcc091824104a2091c12a824d18e6319c6438c57063a30840a08759157a02bc62280ff0f511d6600f8011041a14ec0f047359f6e1f52174c45f010a02241ab81d105260a6c7bf82e90bf617dc2bc4417804e1d6404643738f16048c04380110112007420b87f116c234e46b1815b02be328c6a7903d03320c643c48791079a0f1c1e087a50f361e5c3ca8615069e0f6c31086850e6a0dca5b0c4170112052471a91a9028e3a5c18e8df9049a0c640088123003a40f404387fb0fe21e441e683c70f36147430a47fb8fe2349c0a48db88fe304ec0aa8d628f4f138c6a7813b1b59138e0a381531a4d105e27184a1082d1e6e3cb87a50f221e8c2f383c10bfe0f6c3ca463987763e4220bc4e30bfa048c04384170b2618e47d98ca1078e105408882470f2118e60438593035613ac287851b02c21fec30a863902821da46b646398ed23412271c12308ba021c008801d01ba13b42fb8fb309c6164e2c9813b028232da2c9cca3029a349a271c45d09da007400880dd010e06ac287851b1e0e1fec30a84e302823f4c6b644e39fa6341220bc087011233340a08d3887bf16fc190c6550af9066612682511a5e0c746a7412386b2021c0428089024603ac0cc8c33171a34e4190817d02f60474693850b07e6358c0aa83df0f850c860ce81228333048c0428321033206745ce419983320c840918149033a021c0be850b1b710666190812301d6021c0cc817d02f6164c1fb83e90fae1f643e3868b0a22370a0ccc1990f150c8609180eb06b2021c0c2817d02f604741f983f707d2142c190813b0f861f1c20b80890f1602b40398e1d05821efa20bc123010e03ac0c2817b07d20fcc1fb817d0a160c8409d87c70fb21f0c1ac811d07be138c3eb868b0a22322a1efc2a10f1602b41a6432188be021422c808917822d845fa813f0f860a841538bcf17fa16ec2cf412399fa036422e80850112105c1ef812317822d840b187bd027a04fc5ee8bf5063a13b45d7865d079a2fec12787da82470f7c091841719fa0d648db813b1fd21ef46dd850b0a22320464584e30fae18fc6398321063a185462b87d5049a1a543cd44e399fa3f543e2836d18e60c741e684e318ad0f7e091841719fa036422e808501122e746cb83df028e05246d68db9063a142c2768d8d1b760f3412687da87bf02240918d97010a2e7420b8cfd06b21ef46dd850b0a2236e46e185930fae18fc31c8dad06420c7430a8d8d0faa09341ef879b8f820f1c3e345938112365c0428b9d19fa3f543e2836d1b5a0c741e68d8d09c709343e04417810e30cc0428b8d0246349c0448d39082e353c12881530f161ef43e081691aca14446b6913507fe1f1a20bc087010a2e348218089010e34e40428b8d19fa0c74697824d0246349c61980d908ba142c2768d65079a05a43ed412399fa036404380850112069428c8123171a34e46b1878b0f36057c2718d4f0f4a0c74697824d235d048e67e8085024614645fa91b502962f741908b6101122f041ac851d0a26069c5ff861517ee05b43f187a70fda3f541e6868f1f5e105c2c987f0824714640d28122a373022462f816d1c6d048e67e80890f16048c0a381491d2e38d418e91ad849a37e2091c78b0f221e340a3814902463a5c1e08794a08711946b14cfda08606940438cfd1946410c8d685191ac6056c3c54cfda08646b407e8311011233f46108c5f005a02d40a080cb0dc21b2c3c580af011a091c6334cfda08646b41ac8cfd067e046c05591b899fb410c1ac8cfd023602ac8d691b98a321e2c8d4c141029233ea67ed043235a02241a191a9056a33f48dac1a50f1533f60758089028205246668cd919f60a8428587dd02da33f28d4c0eb208646b4057878b0282052467d91a90f19410e8d6835901fa0c4408c8117067e0d0c07591b5208602b48dc8fe9196e05043c551b9822e0c4407e91ad06b2046419f834301d646d482180ad08be3084622814117421ef47d98dbb08ce1444643841f0b820a1c2be5043a36e022415a9042a36f02246cb8fe918bd410e8db8c2118ce00b405a8141048e032c821808ca36f3fa465b8da1028246ca8dac087011230cc6518d391a4e05343c580ad1a860ad48d9c2a10f8536ee6dd8c4502ca320a6ddc16d02c636ea8d8c2611c7546b61ac8087010a2dd45b08b8d235a02140438b8d16ea46c40a2851917e946c60428087171a2d84289819d17ee05b43de51af879a06943c851ad82322e74075813902c61ef28d5c65d0af946a60b691a78a1e33f27eec2471fb9)) (q (ReplayFast.packedGroup 6 0xd4c083807701a2021c04487bd236e3fa40738a1d144236b41b687c50c723da43e383ed22521f0a0e8c0b700ee03440e891b71fd209446d641d18482041c22f808902ea1f140e881eb0fae0e8471281e904aa15f474e41eb820e05d43e281d10d561f1c1ca8e9a83a307ac75040b782d6041c05b81d0844346b471a41d188ce1194768872d1da902de0b581230f5209041e387c7016e00b40e8846519f5074612081230f520f1c3e380b7005e05ac18e84651bf105ae11087c1020e01dc068812308ba022411182d903a213b40b585fd0f7a3fbc19342d98f82117c043808902d61ef40be850d1c7e093412a8e031dc619747fd4223802200743bf422182461ea4083807701a21174043824104420f341e384ed0f8e05ac05b87bd005a05f428684a11a0908861748011002e048c3c8824102461ea403b8373010a004400e80b105d61f1c05b8027005a1dfc56641e99c4a07a412a85bf1d3907ae04380891c7e0db46b641d183a209441348e3f0ca638ea0e8cea11c4a194c12a8e9c835f05a46b2416b9b76058c2868dc2820f01dc1b986851f1a041c39a848306e5041e3428f8d06aa041c1e487d509063e82083c6850842107c17a881880ef0dcc083816b035e1efc0e882e70f9201dc10b41af82d6048c11081eb035e004400e87c9084e0372110c1070f7d07ae0f581af88ce05ac1b9845f01121f243e081af090215ec11041af82d60dcc22f87c9090215ec0578e7282d706bc0b587c1049a091c111837305b20c740578dde85b3041c3df8449002207ac218422788ca2cc20d7c089010e34e40d787bd0a2646e2111c16b020e02243df87c11c720dcc22f808903d20954126825105e63a747e78dea82d7088c083837302d61efa111c0ab06e5088612391b083d70d5c2fd81d5065107a60f4824704a239620f4ce1d04ba38920d7c19f06e505ae0e882e7042d04ae29d857a820f0dcc0578e7106e63a1c043837301a20b2416180ab020e353420b8adc820f144c76b40b781a202343628f1103d2002405b81eb013102de06881e9011a1b147888f0d0012002c093834f016e058c3b98307044e03440f4808d0d8a3c3400581270f8204ac1b483f902c602243428107148a06b41b68a3514b2076418b831f0f4a18548d2410786e607a418380d1011a1b147888f0d0016049c0b180b702d604ac110834f0ee6022435a86b9065a1e1439587370dc61d7408382d9035e0db4111836f1ffa100c78c8601057e150c3ec87d10f860fd40fd82b4840717c410142d985b2022471283710f4a18843eb42d986e602241fe80af1c3904ae04686c51e1a002c09542278132089c78f8a6d1442145453c42278112412471b8d970a2a38fa110c34f010a02246cb8a210d6a1ae439b86e3020e016c058836d057e100a0f4c1e90f8102de78680b683d30dcc04686cd0e5e0344188845f010a02240f4830507f20bac1e3829303b208847128e1d07720bb431b82a50af238f42d981a9084108861b980d1011a0d2c0f48305078e089c175831105b2088472c86370d950c160f4834b011a1b3435b80d101120c1414682871ba242b46ef43058f8e07a41a5808905d21efc1828e251ba20a0c70e83fd05820b3471f87c30fa616cc15b430581a202341a581e9044e0b641d98deb05063962176c72f0c2e117c169900907710b6636686b72159089e36686b7010e022469c8d2f050642b46a141e986960dcc0428089044e0a6c14c82e903b20bac16b82ed03d1062e40887af03161f82101c35b0c3107a615f808d0d8a3c340688123010e02243d487c70f7e1f3c3e187d3069e07a41ee82030e121c14383876b0e6e0b643eb8fd50f8a0c141b58a451a7202dc196436b8fae3f543e283050bee1efc3e787c307ba048c3d4834f057e0234362831106d61b2c52c84050c221a1482042d98d2e159c71d82a70b5d089e1a58373011a1b14068808501120e443d283c707821f1c3eb83b7052e07440ec8317063e1efc11382b70f860b0430d42278f8e1f5c3e7876f0fa61f141ed86210b06089c160834d0c324692113c6cd0d6e1b140438089044e1f0c69c837105b21dcc39487d90f0618023b7c567059a39ca1dbc45f010e1164044827f05ae0bb46978dd10f861f4c3b982a70d2e37ec70087eb1c050d2e1b9808d0d9a1adc38186c501a20c4422f8087010a116404481bd03820714297834b0f4a1f041e387c70fae0edc3b787f1052e35a477082d705da1dcc2cf87d31db21a5c33b8ee28fe3034404482871c721fc473a82b723651fc622f85b50af11dbe0448583205a38ec1438e1d056e0b043e143b7810a02242b28567052e0bb43e9434b86961f021b5c0871acd0d2e0438d67037a117c044808505360dcc04686cd0e060c440e2852f05260bb42bc85f71efe0d6c1a5863705ae0704362872f0d6e034409187730fe229145208e25076e0dac308cf0d0f521f0c3ea81e90bd218443b780b70d711fc60de85f7065618dc06881230622117c0088459003a3d8c3658e9f1d32167c33c86770cc61d6627580dc87670db404691790d9903460438c330246004400e80d102820524610877f190103461d98c57005e022462f81ad0eb20c4404686cd0d921c0c0e2852f01a230843dd84651901034629786df010e30cc1888011016a3e0406843b38eb2021c619845f076631cc18e8c210282) (ReplayFast.packedGroup 6 0x111e02984468ecb08343b24349938a270c1a448178092205a783c60706093c06184830b079d3b860ac815f1a1d3a8622a84849cff105473f4e9d8bde3d3a74cc7fb026d3a1e3698727221139fe13f83009cb3240c241884a957b0c7455e4811902212ca71fc369148938d61bd8a449c3706d40114ddb880206526ecc30901c11cc62d687308a9f07ec2a74dc389a604da6dcc13b210136b62b082389b3f09641238dd897eb0db42194811890e0372372c13d10221b945fa482b82ca20ac201471d8e921c726b1c3eb0d013536318838c8f071e0c2f24d29827a20461b688109a4700ec67ec279012533ee1b380e301ba0d647ab4cd5836a14b265cc36d025132061fd8c8081a30a8c0684cb38cf218d2640c2a3048a0b4a3cdc02101661e6a639c0bf0045315e184830d03c5308601a810b01720372103c20f040e0d22116c36904592ffe2558b6093ab097c4ea46e383661b8a5fec10b017203ea371c2730dc52fd60b28b829757093c7d340d1848a03425c3c02103b91fc613987f0970704f440f479b825a0da439043b781fe100c37686e90e06104c1db44058ebe134c870879b08092d9e07580bf0cd1064e200819296c305942794acd84f20dec890918b012503461fd836d05a6034438b4abd8176447253cc4d302651fae26c87ea94db0fa420d4a5982a6064a522c4d3210d183e1ff819283b7183c0ed814d02b634a20edc60f1f0e32920e7c1db039d0c6e105831b03bd05fe0a9814d02fd29060458b8319a928d651a815f02b632ca51acdaf02b232e2510ca211be209446ed4a2184c609347154a1d8aae09c42bd48c59b8a056c65e4819850e46aa408c1650251202e184830b07ad201e187830b0269201605d8041063a038a3fdc4dd20311fe611e8ff304711e460f287910afd1fc6020831d228d1fbe22d857e8fd702ec09b42fb8bf63dfa10cc2fb05fa0d7410c441981d60462054c0a908310436054810c8fc7174c86847e1827e41ea0e4c04103911f6e09f907c816f0a9c05b41eb8d2a07aa3ebcf7922911f4602687748f9f091c78d47c5827e46023e0c02722c11efe01490fc8e7f0e4439f47bd84c2386a089c03502251e9e19c911a8a570fcc87c42358a5608d231cc27b0c710c5e0568316836300dc0d847a584e645723cfc0a322c51e461e190f68f0b155c8b547838abe41623bfc35917551df60778b8686cf182c1b3476f88ae15f23b5c8c3115a1a54462476980a61144300475d88d21cda3acc0eb03011cee234845109091cde05685f08e631004169472d87ce0aea395c65d0d0908d631882350ac5180601b86008e5302ac2d74419806a16bc087810d083245ea384cfbf0b311c1e04490bc8e0b148478046e3808245d2365c5bd0af91ae622783a88d6b114c1d446ab89a24272342c4d309d904561bb8171025d043608a807b021a01f208ac051009e045410480808c8709b41ba82ab046d18e62ab8375047518861488f488c3741bc0c88611800e1bcc03480cc8c0302b478e45ff895613ca2f8c5c1090916be01a877c8b4304040c8459b88d2110a2c9c0a30066014c234845122a9150e0518d9e8a3709f404945158dfe1c3a274c4e908c1105e0249064880f1cc42f24405a1c200ec05d84d310621d7c09a80dd09da17dc1f7873b06b209d47bf44038272429a1fac55d04750f7609c9066879311a42268484877340bc35d43b780c200240e143b38932139c41243a18b763c521b9c52f085905ce26c817286e3029c805436f8c4a198a1b5c55704710d6e01c844f085d0d4e100804900560d3e1968064869705a48c2432d8d763c448244327829a42d218fc48709610c5e2dd84531e290c4612c808c860f06b479b422f878a08bc1f6873a860b168422b859a85eb02ec09742ed81de0462174c2ad1ea10b9e043808505b32e0c69142b988be116404487e7056d08a60d4842284470fb415a42218f3e11fc15c41eb86a2179c1cb8621080e3f5c32141e98bee3dfa0e8c0eb02f50666043808518762d9c0a08c2a83130fd4340418787da167a0bac4531fbd05ae29d81e4824711947694107810e02241e28f7081cf118c5fa40d18e1608a205bd0711ec501de0428bf9003a01dc0088123010e041c068851b016e01dc1b98f8d01ce051c0b58185033e06a43f787e30fda39fc2f385fe82d701dc06880e70282051c0ba846702d505d603b80e7028e050406881230022007432e875919c905ae0918011003a3a74680864f13060372068c51d01ce14747c680b700ee0dcc0448147029246a474b8ed5063a08840d48769079a067c3ed40b782d6034405b816d00ee05040ba91a7235105d60688077016e05ac0b6814902ea144c7664175803a0044091877e82d701dc091808700220074083c5930efe1fea05bc0770246021c0448d39016e039c2c987a71a4e06640c381890f5a0f1c3d840e786e602bc2898f8d010e35b40448d3901a2350c12382a101ce041c0b583cd0ff220141fa90f282d720740c18f9b100e3e8c4054107810e01dc0918011003a353c0ac815f19461dfc6b140e783520dca05bc0d100ee147404387fb1a4e14340d7407781a2021c03b8107016e35b469380e702d214446b240e7810e02dc03b81071ada1ef482180870a1a05f205bc08902d602dc07381750f8a119474b836d1c69039e09187a9016e07443e082e90f7e)))) (q (q (ReplayFast.packedGroup 6 0x2bec07f8c5b02d21dec02486d50e9234c40538de51bb6385c6f685171c0d37b60a8906e9a63186c0418bb48edb186c2a18bb48dbb28ec6c8861b176a28e47068e131a62059436e8e071ec212ec0518dfd089a2bec21d8df48dbb46b436e86d51472383451d8d911c2634c40b2861b176a0dc46f28c5b0eda1dec6f68afb014642da36eca3b1b22384c698813f147238340b2861b176a1d243ab819101fa37f436e85ff15f637d40518fe29c27186c5da8a3b1b2228e47068f610a86412c0538afb18b637940b4877b0daa1d242028e0722ee118c7094405894210128c2c169102d3fae225804b226e3fac6d14e139bda0a447094a3b8c3644cc5da461ba30a28ec28c91a918b6364425d8cc7029a186c8db8afa8c3712ec6638a391c1a05a401c8dfd085e040424a861aa36f053451c8e0d18b642d46fe51a9889246a42268df4a35337f462d8a391c1a1d0c28c8d90a33b165c0fd852686ff13741bf4fb79f6e1a1282dd149209615dc2764e1580720ea421785f90a4614fa51cca392351375e26c905a9477009c0168afb0ee2331a3b6c16317061bcc37886e71e221db251cd1b7176a28e401d8093237202946c8850b1c0e38540518afb18b601240538de504fa0a446eb8ded20920fec51d4e1582ae46ec1488dec9473142c70391b9014a36446638151147128ee36a8749233928e68dc847f010a46e462d80a51b22028c57d8cc701fe01240538de508d628ec51c8f5d0a2242ec70b846122b615443788e151e223cc28ddc151012600ec663446f88de014c222870500f946e60418bb5236f142c8c244938bca127424951b5801e015c8008430a36715d424251b18aae157c29f51af8b522752328c5bb079116ce26a84d708b611cc33b85b3226215ec2cc8651217d46b62318e128c430a4432a9130806700cc31051a99c26142c2318e06a34f1ae47c4835aa34b42ec230519d985e37f28c5c421110d46162328e06a307009c046518183ee14a42a64fb781763edc5224ff189563fc4883461586c217b43578614a2f7069c1af82ec9713010418e81e4918b2f7c5b881451711220634388aa90ff21fc4628ba290ff21fc601814d1a1121fe0a8815516f5140e28184fb08c1123e29d804503c103ce02481630fc2000c40b40c3891e03cc061487d910221fc162887ca2f30c34185826b046d3cf601a8309061e3cf28bacf091f4d0d3e100834ea2d70ce4197821b22c90d3e024834ea2cb0c34184803d051e07728b1ca55048e29228b0c55121d93c7e19c8337065e0cec1a4416b86720cbc0b58f1f0506086a17bc2bd05ed3c7e18683090a76078a02ec00900b901c62ab8f1e80df01c40378022a2bb44848aac3370569434e86982cea28f01248245129808a0a340b5512184f6440e186830b2205446e13a88a097573c245d5510d8482412a450c339066e0c341858237047a157415d489d8aae44321cec30b06122274450839d1155444686989d4a21b0c34185827d04790ace25082b2a1d7021401f86469b870c2c1878dc294470a04511507b835a071601881c48f7f426c3df844920f53d5e186830b1ead432601c842e900f0cdc19d830b061e04bc8648806a0bf1544875416b861a0c240b54a23841a417a508c15b0282288c86a8a109ef70c341878f7aa1ff0c3418780351ef543f64a2839d127143e6197833b023943de08e80daa1d30a4404950e3816a1f8286ac4d3100d434606e835901c542f6378819086ff02ec1bf81348a4f149c2a550a78a7e10b27ebc26d1fad087610e9187084a0782405c65d1016406e32e84bb09421eec80d908b88aa13b2840c449097541f611a8460801b06b4006507b892a4412355c4cf0d551d060b28de689e312ac89b866d0e821d5c2784c658f823194827400d816a0db4006870f233941de14290f0a0e3148c2b14fd789a63f5a833c5f70655405e3738faca02b40ec7d946ef8dde100a5b0d015202d1d6e29185630b9214fa377cb610dde1d6a7f4c031029e0c4c06541c5862607123aac24f21ad1d4e255816516c204f43a987550dce1c9c7f48126824b094c092505f806e3dfa82ccbe1027a2e8a6a8c1411aa1371e0aa8dc6a0af03ac81b4fc184a237427cbc5cd1f8132967cb814702be3292820c13b029a32aa814c14d02aa054c673465b9f0a0f42327c64f0cb508e61368238a0130d7c08c4ad995b2055409d8adea00b01248274ffba19204d26d9c47d060133ae6d98cbf02a633aa7f9c29f05f91db60b1876d22c91d76228875c8b37014c228859a9fdf0d0c19981189fd3001c814405d8382001c02e80ca95eb2bd4128826315e53f5e1bd91829fab43a43fc4fd382c632e2325d05f09da192c82b4fcf850e160432c90388fd70da43f54fc7836e08fa50ec5c11439371e09d8d72960302ec06d4af595ea09345804d2d9b8e05246964fbf837203ac86a4fb78786038a31cc2ab0c713ece32e857e95b32b645754faf853e07fc17c4fa382da44327d0c03500fa41dc0404f9b87d6167a7c8c13502620fbc0c04f8787de04c26ecc30f1bb13dfe184830d03b93d1e2ae8f469ef33c642c39110845709b411545ef9f8e18542f784ec9ee31c8c52290e30d093d5e15687209ea3041440b483d855a20f2115d0fb08b645b2092c36d0456002c0924f498e7a43fa78fc30b061a08fa78ec01b002a01ea78dc5fb2115) (q (ReplayFast.packedGroup 6 0x299c30d8fbd00e22924448d1a10d6e1b5c7994603852e220a1cdc3fd06720cdc17982bb006e180c7bf857515322a544fc85c514be0a9444886b107352246185830907f6289c055888f072622421cdc30b061226144c3839b12492a661fe8603006e3dfc2ba828b1e3d0ff617985d7065e0ce410d867f03fe169452a8a9513f20ff45334603806e315a1fec04d073b0a9416842f38b6a2a4c2dd839c8503180c14082f31efd0e7683f8f990b7217842e78a5514ce0ff41ce91910a7e10762268f5c873b17742e7839c87fb16e454c8a55065e0ce420e821b1f3216941868309090227e48f2803d223618f40ee8a490a5e0a2c15083fd14bd47962f085cf0a7e3d721cec661073941fe21b841d06723e6419d805921d510762a18f98873b0afc1978337083a2a641ce8a5e9f7b173c2f0853f0d693e662da8f1f9526378623389e48e331ef478f463d807a315a1fec63d07fa1c642b4439d87fa0e725d5c2a117563ffa6e9c53720fd01f6028807c97630cf410a4a1b89b2421a06bc359034e04641ac80d708a6286a06bc0d7034e3ef42174b8f971e2ec45e8824317852e3e5c78259048e374a5c7cde1049a387a5b4c1db16d22e3c5bb8139173d17562ea84a68db73c4436d4bd388ca2f4a5b4cb691f322daa5b4c151027e2da21d1c3a304b647926e3c249178934b66e38d2c88bf117c0db81f9046d26b64d68c0504b62ec280cd08706fe40628f2c249174d117e0db845f0479478e2338e0888bf117c011461f8d0e187a57dcafb0745478622e84eca2b3084c211505988ce302a7dec35901b204627c9cf931f7a04fc0a48ba29a1f343c0a481451701343e60481411a1d3e863e480229aa33aa45eb8245178d329674484631cf12ef61308249177925360da85e49297252c34986871299277e5f08b930296300a462c9df118a32940ad8d50918b277c462415f828e057c6b8420984123e827fdc26b22b12546223844308e210924a7c94f20b22e4a4a7c94f1aa6054c695494f828e04ec6d8494b9296253c3468950944b28946d88d53027e3a8a512ca251a56052c6e24fbd88ca2e4a52ecef108ca3052512c157027a35c20bdc9d902f5286e0d3811c93bf277c50d8b6902962dda50dc1431f79277e0ac8ca493b33fec09749cb9436272c4ef815713b1286e50d8a5d02a6289250dc15502be286a0f8c62907c9073e0e782fa83db07c40f64a3983de28e28efc03d232946ee09c90bd82c61dcc85e446f88de46ea8eecf0d0de216828edc55b08c1416e28885c49b9f1104221852103fa179480084dd0ab6373a286c4cd010a1eec250905b09da14343128d928c2305a483786110b414766024834a860f05a418351d788ce3aa28eac44b0e85184e269866e81cb013407245eb8c263c9c2f585789b7705a485843f5855a0fd20f6c1ed0045183629280228bd317a43064197832e1bcc39c84e48c5718ac33d4d2783de0aea2afc045036639741358dad0abe3d544bb85e50bfa07920d7cdbb1a4e06bc619436186c217ba8e9c557047547460158060a39f18cc3fc51cd8c36472e73c8201167d472601d91c7814e023a61ccd7902d230e28e2c4a522913dae2e48f6a8f0f14940dd45df8bbe176426f46af8d5e147a3b3c16902c635da337c46908c110fe1b38023087e03e425b45b18cde16c43b387869ca73aac6c0836d1ca514a60fb85290375084e19e8331042545d61509049048645d2862d1c501210d3e015834ea0ff42ec83f417989b220c48438179231e1f7c86251c59fbe0a3c29d90070902470e24e84a52071470685d857108c146fe021846b08a61ad421785f92176127483f50cd8b3e16640fd854ca06312843dd85370a6220ec82d4f7d808642742184ba988a63c5a5b0c0271eed26ae0b68b60933740c478590cc931b05a42d0498b8916122409a482f85224382413c1cb23590e7e1d6839f131518d622a84570c69208e41788270986208a417c4c9098220ba1d1cf7d17510e561ca83a7074626324cbc3db132e26ac4cd51bd86660d0c08e51bb80a6113c01c8fe300fa3dbc3828446a37300fc28d51b788c63aa28d6c039089e014c03f4ce796461ef6100861a8e7f05540a68ce68d131cfc3de43db8cd61a220b5c04502d507ae1ed81eaa343090c8d050a38176428a508c14d1421420e26a908297fb013c5fe452b81d614aa842c087210946a631584608df719fc2a291a6869f3ffc37d834ea26f112c89b50d781fe4612730c5f9094d03962cf8599053e15040724e298a223a9a3dec7bd1c52091c730434f869e080412184492186435a80bc0bd1ea93fd62ef853e9fe30a3c2bd4fab8b321c245e54e1788023aaa709c5df0b96129a706cf271b563d7a703c4a11bfb010c8ab4df5804e3d426f2d0170da1293e52786d49b3f11347ef45738ae642326c8c0f7026d02fe02a80bf088603dc3344d318882447c7fc4cc788da1cca62dc0131f552bee1308d9e93272bec4c94bb584e63fd257dc689133a267c25f899493271a244ce8992947705b47f8401b8036005403e49ad84b20984704499d9356265c4ccc9ab13591a26344899713562662344c68d0d221a244ce4a3987e60aea4d6c697135926ae34c868f135526663468687133126ae34a89aa8edb0cec2f184b285a30b4404c46dd8542434c824461b8c362ed451c8e0d1476364436e8cc70eda) (ReplayFast.packedGroup 6 0x15e2388056876f00a41db40c78dfe031a02ec00100b90036125800c933316944cc4b8982a2418a415c13910552dde0ab860e81533cf4054466182da34aa2fbc5f70c520f0c33043e787ce3e6a5b8c50706490496373870d02492dbe327868496d73c4439e8f78901f009c4074afb86ba45622d1c60906820d1430382b50b452b6600581c09277135c8ed4935866a31c2499c03909aa0ea4730842e8e8b24d44998693126d0e4e87e8393074a24ea203c4cd093e126420344cb89963d243a24ac586f609ec88049938aa211b44c94a99809a05a404b881fa0d6207a25ac4b31bae12d2549c465167d292654885488e7f292439f815302ae053c5bb4a9188da2a260fd8f4d0b3129b6508843094cf04d4010823e94bf0fe42d282cd10f9292e0d982732345292651a873f16d605745cf493196de05445e8420f841e00dc040801b06b2077239fc9310e7e128c5ef4931946a2e6a2f4c087009e31ca20dce131f11102e1ae82e508350d461a8840b1f3e17a2497c931087224ba36dc01d0022036a0d1c463166d04260d18f2081af042406b43dd9e861b6c1ee48259fce29b20fdc59903f6167a251c15102ae2dc2203c707080d126e24d84a3104919c619e818087470e8c57d8bc70ce22eda1d1cafb074526d64da851908ca2b7a4dac1411a562b640a989b4941f0a3480a49b5958a2b6c4da89b3141e119c5724a3f89a218942764a0f8cba12844a6d1e120351f8e3268659200e14ec24e894d141d11761ad8499093e1ae4029844f0072115422e84d102b63dec3f185e4947b3c9c6d584348fdf155c13d91aa82b7182c30484408283056c0a0814d0a3234aa355c6ab0fdd28c62338d7c82b705040ad8d70945f151466a4833907620ca516c33506620602511c47908c1286602184a11f6d285e32a827b2261284685d905e941f0a345c44a01840200ac4c249f187d206024f4c5510b6a17aa4ebc2890125274626c813086e712541b949cd89a61c8c851818088df00e423747db84b608044a545479faa15f210dc1ef0a8e086a247c9872245081e130848f1b9502e637180b9040d15862b0837d1769123e24782590a76186a3c8c46b09aa1182247c25d048e0964120848f0f2211946cc479184820964123825d091e1e442328d8e8f23090412c825d048e123c3ed91730f211f6e2328dae891f1f6c2ab857f1f66195c6c580450f7606cc247900f03c9268688781808fb7285c6c48d9514321f6a4cec48908c11e462ab8785036614ec02287908a8f0cc415d405780ae151c22249938b6a167a4c3c6cf0131261602491230d9e3cc24bcc4610c4a137a4a5c5a92335228607481188fb7401c86c8fb28f3b15442db88188767127c1d947758d6a14848d346a59e563502351c4530be118f68ab800f088501961dc80648b870fac5e5456987e63f32278c03903da1a9225cc03500f510ce1a1821a81f303e489643fd890e25e21e8c62b1f7215f21e7c24508650d2601d851a85e702d43ed42f194aa09a4179834908a612ec1784349807209a403885e3067602b418b86b508a61214217845708b212e42358647008e0d221cec16910b10d262ee83370d0601c405685e10b9e0cbc2f1833b0c32129c28c851709d60464040820d0a7e206420f8349073a27c44c98a00869301c41a48a08873b28440388867129628b4548839d14ed0bce1798a54873b0404837439b889613c21a4c993141d0c368cb819085e709a40388339066e0cbc19d89f906920bcc1e480af07360c34544439b944e119453d8e0714de282c50890b485e709a4197833906760cdc1a485e300b2299c17980af096a29bc2898a891fd612ac505879d0086191a179c2f3061b142c17842f3944e2a245b08a6e85e3119453d42e18276058c42c42819f6a1bc2134c9e504cb00fc8e342558272058c463425387b626744d0407184a62954038824104aa440c132824314910996134861a84ab09a412980710482095412d824904c90956134825300e2090412a8a3c84d309a4129807104820ce4197821b073509a60de807105022a4c124826104d22792140c25300e20904881916322fe2792134c07104a6090419c832f22fe086c1cd8265914228ba12ac2431142292a129c0710b820bcc12989e504ce2a4a129c2f30b8201c4120830d06160c241298a3d13d20e6c16f82f1046e292c12883cf1d51094e038824104a60a04186830b0612095411b82e1079d095612982f300e2090412a839b05e2099212ac9cd04aa28ba132c28100e20904780425385e601c4120830d06160c24132839b05be0bc411b83d104d20954129426993a209a451f439b861a0c2402281dc84cb0bcc0388241061a0c2c18489cd04ca09541e88a2f05c208da179c071048243c2132c26504ce09a45184265939a09944eb425384a6275a140c5dd0b9e17042e1866080e301c42e08a9300e20a042e08fbd14463782169d02d1e123ff2140c0710b823c7c03885e10b9e0ce419d803f21d60164140844d1eba170429f407194aa01c417985d680e30ff417985a506720cdc197833b00e20e6c2de8a9513f20d2454982a51ece012416886d10dae1c64351861705a6119c4f2863d223600f42978a491efe15a43ba828b072e297a1cdc47d13f201c44e1807100920bcc2d28a950b8a0e747ef871880e319fc1cd8339066e0bcc15d8a9513f2))) (q (q (ReplayFast.packedGroup 6 0x156c4b841f1877e07c22a7c0871b9d0e2e2a7838a90bb148452443518d320d42278c05109e111be213846e8eeb1dd433f4179810e05e22afd1790abd20de1a28341056a274a2ecc2c31125172e2e585d90cc5124631984910bc91a565da8bcb15110fde1f383f686f31544326837912e11a4e34a86930d2e1a64460469391521a4c45541df9f1a3d640ef46879a1e2e5c0a08cae876322ec45f868711790eb63ea87cb098e1ea20fec3ad03fa227c1d88884875b217442d83ad10d11a3e0098b868b3f167c34786990d22230a347c8bb0d1e22fa34ac8bd11761a54453415d82ba3aaa3b5c83720110fc66d380ff19bd0e5e1cb8941123e0b044934397872e0b14161891c872f246c1668924830f0fc40c38f6887270e4c4948937072e24aa282c76b0a0a2204454497189ae32ca456c0bb0ff604d2346c0bb0731167e45388a90d1a22b21fbc1fb056a167a0afc9df02be354c0a48ea287b71ea43ea84c30f990e7e1fb83f30b3d0e663fd813082bb3b845c0815d18110e561ca8971073e263c1cc899084a70f6c129899713321a4c4cf439587f20e544b843d79546119459043d587ae0f541aa8f8485670acc818448f8092123a096c245025945163198388a26303fc0248deca25b0fc40c3838880bb1c0c36f805ca2470fdc879511d882611246d1460f82d2054c307511b81120a4a661c02d198539962328e64a223119475b4ca782c605a4653510f827e058c8874fdb8de61bc43738f111fb5443e3b986f1170514a6294910b806a0c0a881c10105e529661fd8a589d5b11947564bfd806a443c5fe4de9a1fa377412e8de8a1fb098c87e43059e9a0c12880c0571ede46b410a8335096543f612c8e5e8c8f0c7c25884cf09d907b60f68214875712841d5406d807a0244042916522d601b432350f7884221ba878c32b0bfa195c27650eb861e0c2419d832f21ed031e01580c68cc305a433050e58db213ca824c2471bcd12de07c84b6818f0804824832d018e1b4a730c93b1cc1031e0638060a00700b40a6900320c93dd62248f74a1973d3480b50c98cf219cc28f40bd817a02ec26f46238c461a7433150c38f1e1e8416687968607021c18150b98d3a43ca850c54d202f167438482b4900b0a3c4024ba981462ea27b9c0872141339e6738e5e976b0cf47a68708900b14ec79c47f1947e25da146c551051a04aa3f1c14d02a633a22b4c31d223906c60a981b0856305540a68d0c84e70dfc86f88048363053467640fba00e129424e903b0a761f8a05cc31d008202240d9855d04e62ed45258f7303620dd4158856905fe02e407480f901f515860d985610fe2405c01150878932401a83fc555217141ee2ab827b22d9418e7098434a0af134c39946ab8d5613b2827c287221540567dd81809f6f359c74d8fb71c71403e1898159019d3ff607f8f7f8052461256ccacd1efd071e018815d04ae0c4c56c82570626071a2fdc5fb22913f860d985469ef70da43e84d4b9ef6352a33bc4730ced24ee239893a914710841ff88a29f9b3aa47dec15707f630ba7dbc4d315893ece2ab827b1f653ed667e8ea69f6309040494f9f8892430a7cdc3fb10550ffe70b8e8d07fe397a7ccc03f21d13e2e8d087151b5128e63868a3886470d541914f7fa15e3a9a7bdc0bb13a23a0a389c55d08e61c1c38984609ef303ac8254f49809a45d20e2c00b03893cf605d8f3ba1464212795cf33054a4442414d149238a20a2790c01321953c7e8278b6b96d61aea783c02b1eed15ee2ab827d0af538fe71f8eea9c2f0fec70b4e6188e6449479d846095b7055c09f8ada9c7f05840b190dd1ae916de138857c86fb16dc1be4de188ca37121bec2870c9a43d211dc37d04751f8e14687e30afd0f3e51c83cf1c7e34aa112c24b1ec504b6150812c81830304872412d86da05b481f86d10dce1c34096800b044936de1f98fe1057536be8e7823c82533ec40944d998dbe033a2a3c5570a8d274e3048f068d3f092c83d43eb87d61a7c87946778cee2a224afc4cf093245422c0c53b0b0125762338db6899712ac24b810309950ca62fe8357065107ce0f98f4c87533e2c1d4495392a6255c4ae82c312c1254e4af8953058a25624afc2c1059a257a446c08709ba42ca345c5f913a508ce2cd867f0d6a1bfc3828f6f23590736870808509a603ae05d803b210e04c48518181145a03ac7dd80f5207a036c11981cc8a0b1a2c34788c081a713ac1ec40cf81a6000c067419f89a602ec85187231ec200ec8428505033e0ebe516905703010eae3958f7083fb0ebc1d5888c83ef07dc0fe802297972f2c8d483149b2b1ad420d86fe94cf14ac5334b1988ce2c626c7c469089a110c8da84409b173e242184d8981120ada6a0c4ab1a81321e6df8ed902d2321a6a0c04d069533567768e790b523bba65bc46517dd20de19a883698e736fc07f8d0098e332dc651813d19c9315e0a7813d194d2ec609e8cac88170d7420581d317612fd67f38418977b118c5a64bb988c62cb21b1c07306c528ae2338a2a976f1a7c8a24b9f94422ee41258bc887d30fa4075817a97372d345918641167d10ce19a843284270adc1f6878483df07bc10982ba958b155c5624a39848a2fd2251c15509450f7e14383de881b0214206495184be2ef21d3c05312a10e7e1d3839e93331a444cc42dd85ba28e237fc4532191) (ReplayFast.packedGroup 6 0x2f1428581ad049e3cac60543079e36186a125c24b060d3cae0b48f369e371ad42978b7b17c21a7c5e246ef96f6302c3778b9292cb17043f74643886e09b40c2858308a600e437f86b50a1638541d4831f1ed606e4321823d0d060dec605817d02d212ac4b2866d0a2e3052743c1850b0603bc5f64e5189d61bfa387c0491ece04140158201204508960a783130e1e0892660c44b14012a7e026809c933b2aa42258bea8e0b2a7c2258bac8d733a1c799427584ea371413a85830d721c1460180a523263b3c59f844b19823ada382c2750a86300a35cc2750b061ae460180a52326323c6848ecf167e040c014804920a21aec7888f31013239e41378d4c8d73027c60182758a322e8c13a85430b0636f4577844b079e36d213ac2751746160c1e7c469010a00fc6c7844d22ae462424c80f90a1612ca13ac6b9174636d46258dbd15de1c1465e90e12392369c7b38a010da2186c3868275133a0f3c6cd47059fd6142c6e446b98a862e8a077c67f0ee20d6c35c87050a4203bc8d648ad809222b47b34cc38a16302a660c3c900e22d3a5afc51304652d3e20e8d8f007e455c48ece131239292e235914c9267114c49947eb82c21faa208cacd1d3d0bde2008bf284ff09fc10683330662104452582f68ecb083401b876504d63c6c3c044599d1e338c75383f5829a26321bac26d06ea0fd2223d0330656127c86d43fd805e330a1d3cc7d0c3633cc718869f1d250bb66608b5e81df113c01c83a7088e0bb407783330a960ff2223c053088e110c8008459169d0e9e8c490cf074d1a7e11285150d3d33065ed8bad044a2efa5a7c33311412bce21282a920012bb62338c0692971ef430d894b190926768c78db09107047c2538563133915b62b6888295d709641238af295d32d3c15282a11ca12b6e56d81050206330256dcd0301fe37020cfd0470692067a32cc7850ec21d441f6901e8ca7134c79e45478cb22bb45708163157d052e0a58b2115d604f456f414b82962b6c57442e3a03a0b8c2a345bf8ca616fc2db4885a2562212770c4671cd52336189814f02022332325c53105f620ec1b3864a9d33127c8a184ec9cf724ec610cc21125117ee195849f0bf537563df8d749b9f058c83690989b5f058c6b84d99805600a4665490782c630e2478c31311e11aae143865d0d55162648388fd0b12240a6c8c3671b2212ca6a8c2a7178903c68cf8627055603c26a6ce43054e3bba078c0f103011986330877a947f155c04484a105f600843fc8fd5211628fa5b2cb6522822df2494c9771eaa129449490de8297055c0a58d2a84370d9c25984db0261078602287610a7609dc0d9821b03c1349e2318b529a1f119c5964cfb88ca31ce2318aac94bf2c8c30d8225161519663308a5e8b6f155c2db42fb80863d7c86882fb01c518c63188658932331cc0828990973f14dc5cf4813871218c44094cbf89b23cea659c11f0ac532be14f855e9843127484142df84e2155c022853b0ec204ac16f9060979337547ef8e4a973f40ec7b9470f9b321c3a5cbd0070a76470a3d2c27123a5196e3d2845b21f5196631984608aff448413d855720f60dec11e8021036e06e415d872d06820cc41f98e990cb2196c2bf4a35946a20c240fc157103d2e1e2d48f2a903f05a440f8dba9703119c73d43fd889e014c22383fd06b52d3e63182a319352bc612e82611d51032e18981590195254615082a517911a264a886891aa1230e461903e8afb19342be4ab585420a9472349718072113c1ad86b900a614dc253848712e211642214549a30e418c2a44aa388ca39e245fc8bf2111263e042898e9493134c5244a2f945e1c8a52fcab702ca2ad204bc661012d29263918a35a1461d6455e4a2f89a6021c02090a32029288609e8fdb1705277e85189a093a720c48518c210301267e19d833922312046220911f06ce20424cccf11228d07ce25081f2932f2b5459b810115e126460818cbe8bab171c2ea494b84b6252a4c7c7fb1ef125c6029848b090e0e9c011494181fe20aa49bc33f07111586044856092570d9c49580e28ac301142b049338072441470983a88fe317347fa417182e20ddc09941f39cb6452429a883b007e021467d90210fe101f67a681f300f922b63678da2870b0e14456492b9ede036a20cca2d08311dfe06c88a086531dfc194807e92532084517492788ca3ba2413c1631705030e0298f6f0186209a48fc03900a6113c7f1909322a61de248ec11f0c15246e2338bea8ad3043c2b4489f857e0bc41418e5b0a76421c81c446f8d7211bc1ad487d8aee412a1d8c25303520ec2376c5370af10bee29d82fa801b00ac00646e9913e28845f2462b82b629a20a2c4651ddd050e0a1887d16fd050e0a08c07028a2e5202ec62b0cf618b4230400d8626092c006836d02863d14376805d0dd116362c691a08e2b0a8458746d9854e02722c6c7150b1902760b68fa30db20272461c6d91f4523067dc859e914f0a8472b487d9a1a052465645d990fa229c52f85d8914f229c160889a8b030a0c2c048bf8ec2084e1098d26902745144098f68830f35340c348bd88aa3eaa45dc2771fc1030626780c087d31ef45a7419b83360fa244fc391173d102e09d90bc85cb0b94205468b899a24ca248c30b0921077e79381de81f744a407d460b8c161a2a442c45b1b5d22068148a3490d3)) (q (ReplayFast.packedGroup 6 0x147430285370baa047c253810d0cf6122c2078ee71de2094c7ce904f022a3adc14f8a9f1ae10e6e15f82f10d3234c428985c1015e0f2436c8bed18162aac1cd851d18291b660578513021e114c25c8f1d01021474023804f0422302c4f38c1501520dac5c986d917891a6609a8d310d32144c2e080af0792132e55583dd16f6302c2658bec8d3334c40ac82bf05e21704057873b0a26160c22986b50dfe00e428e8f270baa047c18f810d0cf6103c6058bed182a12ac33689a5132a1a644d14d31826a33a62318c1086d7155c138836b05523fda0acc15909c209d428c8ce909761dc42248aef004e26146d34ce989c209d46748d31057e0bc425d87bb0a6214dc30d8a2905a620ec6cd84750ea134c63b88aee99d31384673cc8104e933067408e69147635221b9c027102d07160818ce70196447436440cb84c6339c36686c90e061b7c8078373038a032a0acc4e104ea0564660861b19d234c408182d3129638840448d370aae292c7408feb133639a43098d489a6f040c4a586a69a63146457749858f7a2612660ccc119d3146465e4cc19982056430d82bf05e2138413a851914522bbc1698d9b0112155c50e8a4b0a6214dc6e4883b1fd619bc6da4ce7805e388a660c4e1198209d2562c4671d8505c62338b4c819700bc065415989c209d40b8861b005e160c28c81591b4e28a465e8a270d6a1bfc07782a5040e17e46da8f1908ce1b446e586c70e1a14c404691a1107605045628d9a82b3138413a81710c361464017858321fa369c65e8db101de0a940ac8f131b69111e72f8cdf0d3e38820b8c44719d2339c01c84d3057e0bc40b880ad08a61ad428583a90a4a17a420480191f2105c6269817117e533a630d84e104ea330428c8cbd1b621ad42e0852f1ca21a7c2db8d9a888f138413a84471982339e32e82870edf1cdc2e0876e99831464640474588ce3462223c61b09c209d428c86b50dfe111c2978c810b8239442db85171b5632f44a78db106261a7c3a28d9c9903119c6e54bf38072114c1d485d302192e1e46c848111a10b3e1fd8257059d2ace13a80d10269297e0c281630272231c6db88ca929700ac0248201204924960828dce904b053c85a471b872206140b1813d121a209449242d1a1561b42068c2d1009700f4642858322ce00f41e7918f0a8631b45608c7718fa411c025844b193216a43ef8c6301a2320461b871b080a104c6d18c2683e70914477403da31e00f404285830a860f3c4cf894b054a297c7b386d70c2e2acc0f98e9b208e2e1c76e4ab3a31e3a4c82391af1d8507ce7b386d30e4e463c0c2844b221222b40f99047156507ce7b084bb08ee142c54581f2956734645c38ce894bf463c5918b2b208e2e1c5a6494ba2ce2c5c7388e6908961d0c4e9470f9ec211fc25d42d185a21c3a478c10502022aca387c5830a86186c5608c8500560f3c63e8f770a16324a168c26505a117ee0b18d3685a3160c01f854305a243a41e785fb0c3639c459a8e9b054a08047b383fb04ae434a2fdc61b175a1c3c30d803f21d206144e28b2b16460acc7998257022e17ec56986d111e21c3413e8a5e85a3150c01f8583079e0b447388edd12962cd2168c61b175a0b4459587db1d850b4630d8cc10c363ccc368870d234201341528b4d16163ec42d48b8719fa339c1684bad962e39a478389d38a163a024d0cddd0e86378a2d0d06b0b4123c608088f0826b04d4601473788a61cda4b1c469088a34c4007915692131d0c5f4489f882607fc8e8413584ea093c09a48098b82227a127cb630a16093c2c187628fbb021c2698a2f20fa29123b1c469089a2f640228d8f22ae14d424384b30ddf0d0c2a5911e849f2fe412783dd0a55189e1018f6d0f0114ae285843f975a2fb21cacd9304a60e54755424f96c6093c5fc442582d21bba127c175049e00dc0c285830a56166c33f89d3084a021c1a68d89054a142c2418f5310121f742d48906884b1094285843e8a57189c12786ff0a160c7c2958bcd17de2fac15285a91b761b5c3b18da90a2e2fca295c50b0ee226845ea8c1118162dec15285a902d212ac0808909131214ac4b14cc397aa1ae46054627849e160c313424f849e2d8a5d6c7431815093e10680ad006e06142c184530ee2142c30080810036005c02380fd114209fc6058b7b17c2053c837413584ea093c09a4a6788d2113431384848ddf058c5c8413596c62fe453384690a16160c555844d1c0e363c2548367030a302c5bd90b50dde053c26980bf0cd204d45f083770301299e2858a668e0b242484788ea860f1c141834a6797f20f741838aab020a00ac8c28c0a860f0c1c5d643dd97da112c555424f84ea093c5b183dd17f1274e39d86278a2e17121eece870ee2268437f86b5092a126431389e70c362dec4f2810100620f745c9847b173d189e37f849508a6013470a861b16f62f54608810100620a942d48b8704b62eac1ee82d117c22f145c981ff233e189c1bd84d31e42142c53349a1886e061422980390dfe142c18f8bd518160a940b484ab112e21d41f989a0849f093c5b146a389a6274a127c771049d092e5f08c0b04962f12183c7431765093e13a8e8704ea093c32186a3060d190e2e08e510b6d093e026827517f2093c3218b7b17c204040a7906f19851a8e056824f0b820a1c32e876f0d45093e026861b1822) (ReplayFast.packedGroup 6 0x56430d903316f6013c2518bed04de0c4c5f0426f925e24b2112c275026a2acc0538213159e2be401f826f1eb60404583828516421a7c7c182248427028449941cf808202242ab82770f0a1d840d988bf07da084c299853905761b8c0ee8345066607e40e783030922288c45d449f814a4042247c5ab222d0176899805c88f3118c744441588c609d202ec18500b90b8e13882e2881f45cc2bf43858ba20e121f2c991132d051e0a38cb88257176c09543b188da45a21cdc44d12c50dbe15f869a86d70afc34442a988b622f20afc5cf02bd06de0db82a8833f20bc0cf428d8b6a0a3218dc46d218d0bf660e808702822d6c0428139172205a45ac420b82b6153a0f0c49f106503ae04380ea82571744446405d809e160c095805d03c2144c3b182fd02ea3f7c82a8449063607fe0ff8f670da61c9c0b69137222107fe0ff820a8637415455142fd8b061d8c18d83010dfe0c7c17e431b8a322a8a180c1711ece1b4c39384671dea44dc76142fd8156114c35a85af021e0064040856903a62bc4421888b0982222216dc4650e750af62328eec8417119459341e18b06144c3b181e102ea3f7c22481e504161ae459588ad19e5082e68888ad168d05ce2c18763041605ca10ecb4d040b112c761417382e6343c0ffc6b9168d079658b8e6919be3fac74041e18a32069e23286d882e722b43a2405d8256013c15f82f100b905be312865e82bf171c2e685c9094a25da081cdab1e4e25d2074c4631d850356074805880bb1194022810301aa144c0af8975085e401c29e851d0892383428c847d00b9057e2c1876302be05cc05784a1063e1cec0d384270a3a2cfc706816e834f160c3b184a10e7612742528bd90636186428e847d00ba29f481c405d8b0601720afc173008a0a0c0af8975085e07642248519167e069c07e80de834f203c15384671c89057e2c1876302e6128439d8b3f02be14746d5415f8b061d8c18f84a1015e057c213816f916a22bc2618d4d101d057e25284a10506160c5ec851d08fa0176778805d0b4e3bb206ac10302e602bc0228583011209ac0d980d50c4e144c3b184b70a3a087428c873b02de10bc23e8b3f004e078420a81a710c61ddc0af41e186020bf40ff829f091d05be13580450c4e160c213849d02de1a0459f88b1116a22bc45b84c30b16203a0b7c3410556157a06ac1b304d60224057804517b241844ba81e5089a081424e80d501b2008c02c834701ea0b6c2af410382e6040c28981e102dd08460268049159507862c187630a321cec0f0420b82e2112c56241fd88ce393a0f0c5831a9a0842081c10302df14646844103836609ac0448173015e01142c181e10a261d8c0b7842f020603a41b5916f04161e02081c5190e762cfc081884a82df0114135853d05be02bc224816f082a146423e8ff3042105be224826b0a3a06cc05782bd041608140ea851908fa1994108829f1cba3fec6d682fd08b6103c1f281fd02de296a1b5c0e902350af61358781194236ca108c115167d07860d9826b008a2f64830897503ca112480681e1053e045428c8b3e83c3105413580af08fa0bf20b9c17508ce1464776412b809e34c47ef844d17da04ac6988fdf0892330c6988fdf0892160c095817503c208440b989e717aa2aac5c98bc501f63d9c5f08a390da108460d08aaa83db01142268d8f22ae2f64256853d094d06865bd88ad17a904ae09a84e10b0602bc1348d3102ea0a0c16f8fdf200e144c2e0844d0b0204ac2aa851d1fda39fc8278205057a0d045cb84ca8307155c50e827115e5056639b8457021b0f7c28f407b88c62e92027c07b009e05646f0407b9746013e0ac804f0a2601ec08681830c36119412c91cb167e466c2d5851d1de106260b6861b005e119439d89850d722c9a0c1c58301562d7c35a86ff0342147418f816d0c3611941528ef10b5619b4461858d1d6e29f453d8d711c8612ac043909f0aae288c45c416d88ca3b9a086c159009e144c551807b8c3604d403d8aab021a2f547b3894b14021b4436a84c1020611241ee870d0eae11a40ad8c0b13ca2dec8d084f300862f140b684310aae3dcc5c9410d821a2aaa03dc61b0b062d7c5ea82a517da160c5af84530d6a1bfc18f8bd50342147460a85ab1b5614c42fc80ab031215ac2b984790aea01ec08780811e3a41346058f8b178901ee01c811f094e19ec2448461002e060c0d3807a831330542c18c0b095619b44d181891311068601c845301563654087872918b6020400b81ed06ae036a086c10d0fb63042086c46317ad02a68e6858319aa478c34c8b8104b2466a027c39b057e0bc40ac810d08ca013a02ec0af11661e8423a805d0b3e0ec420a836e813b14dc2528f5e809f02bc2c1804f0a261b642e083c90e76027450e82710a6214dc28e8e0d07a23adc53e8ee71de228ec2cf8d7103421a3204ec61b167e0b4c721404f815e160c087851308a612e478e80810a3a011c0278211132a3b9c7788a7d01520dac6b88d4d01392656229851d0d6a3c9c08785130dfe02bc25c8017093a12942c18bf31c2a3dac1a0840f0cf6197c05484df08c211e41298ef0821b0afc1788465015e1b642e083c90a2604346848eb71fd63b9a086c10d167d1cee75b844b167d1b662338eec8d33119c5a041158206203a086c0af0b0636545af851308a61ad437f80390b82))))) (q (q (q (ReplayFast.packedGroup 6 0x5640f88089045a04140108583085e10c42fc849d23622bcc15582050b820fb411e909d0276055450942058bf246c47c4852504720a7c102880e855702242348d8f0cde447c27c84b284d707c415f82f1011208b40ac81050042009c02e826b148242d4155844908ca205c0b18d73142635bc2ab824b14390aae2c1804302b207c413582ab004201745208089004e08b421784310bf246c411e8ea91ed63e2429287f904821f0436286c91e22104c84c81e71abd0aae15f82f1011211a42268d8f22ae056c8c4843101f2121c2fc882d096613e4337426b83e2008405d826b08ca3bb450e842705f509ae2c182bf05e2010c0ac81f1049a0224010808b00ba10bc21885f9093a46c41358531047a272c1c28f7c847b17040218431057e0bc40108027045a42d411e846514c2092c75a426b857a0082126c08908d211346c7915702b6462421880f9090e17e41a2423d889606fc4a3422b84da02ec87d822b06fe0dec22d84db0556276417a823d068e3efa11dc26d0475083602d820d02b1083e3b18283089a363c13784ad13820d62106c1f1015a0834010822d08a605d43008081008e03f415e850b0ee23bd42048d188037083400d8081006e09ac3c0820f0efd0566010824d02b22a4c24880210c3602b42c1846f1c86132c75b4159849a00840f88a9300421194010805d0b06186c05682bf05e2022435a86ff08de17e453e8eed1d6e46c4138824b02b23b9c18f8ea30956098c445435f8e920fd2126c35f004208b430d802f080e2c2c839902d049a119c0b186b7169a2b8c36683ab011a05345694407815a186c010822d00ba160c3b886b50dfe114c077850b0a5e0c7c23384070b8217c422b8819074e1f8c84884c0880f393c2038ef4899742a4784902c89472cb456a83e516920134204c14d20dd0d7e044835f0aae09c42e089650b6e195c204875d0cde2714269888488130d7c4b28a4b0b7e0084116864316562d445a38b23009a05a4140860e86bf0174010822d0c360d7c3ba817086bf0d7c26984091c6a1c8c05d90a30a161d645168043206d10261af8171015a00e435a86ff08a6142c1d484a30a4a1f8c2f48409008e130483781010e8913066888ea70202032a1afc35f0ee205c21afc35f15a62b8c25c8b2a86bf02b437f84530a160c7c3b3817d10e221d425f84c106be145c6d544b9829a41e2251c26d06f613ac1ea449188ca0082203c16920e50fb6143857c87871134234815b085a10c486c84e7002219ba1c4c4bf10cd0d7e42a8bf510f10c1e2328eb8846f08f48ce823685f311348ab891d086108b6010808b009e017411685c11bc20a162c084eb200d0a0e0228469089a1d8c8ab815b080d08b6010820980ba32020f8c467004106fe2258b6b03cd00861af837106be09a41048389020a01742e0802105063f7c224844d037e279c5cb41bf80b6045c142827e80430d7c10481350712041417682690092016c02e8583037e010c010861b0056354404c86d30826414c22483dd085e10c44f38b9308d212745cf4021813a170408282ed04d2012402d80890aae09c450e85b7030606dc298822d00560c1c01089a903e20a7c04c86d30826414c1ee89e7172611a47b941f184e21e9417c8f05106a07c41a3868c804300ac50e85310b8216dc2ab8043020a0bb427082690092016c1f68021053e0264369841320a611241ee8b9308d2375c408402180861e9480e86290042036c06e83c31396437a1f6c02b0b8216dc31b8043020a01241f6829f01321b443698739082613947ba905287db17042db863704e2010c80e802107da125406e43ed832e13941fc874b113e0be2183c04900b60f2410c83dd053e261c829422d939e2e141258f7308d20c1a0dfc35f026a08241c483ed045a2dec104813507120414024849702a22f1415380990da21b4c034870d0826033c7b181bf23a108b609a810505da01245c28b6d174e00a46f68151054e2ecc186809909b2058436880690e1a2e24059800b045a04da1f6c5c104e216dc31b861b16f60414024849702a2065c27283f90e8e1d2c788841301323ebc8e8438987060dc41af438380ba2e8a1afc2651a610cae819832b0bfa45221accf5517b1035604380d506050d1641684b485db04fc6e7428580922dec78f8bec84ff09dc481847f10a509de2d2847d1cb108967148eaa841308248b3822504d209dc4d7827f0b820a0c5cb427f8412459c13b8c73026909de8b3813502ea33a2137c46b0e0d0826112826f23920824555424b88d64692104c2692392013c270805d0b0602b435a86ff08a611bc24e827704fe0a1439b846b02b20c7c28f861b17fa092c4ee909d0412192433a83830c69092e026824a850b4724674427f8dfe02b42c1846f009e138402e8ce90e6e11ac0ac831f05b209fc5df82ed17162f6c5f587110d7e34a213fc05d02fa302c3b384ab122909de37f849d08a609a48e484e100ba33a439b85c108d616dc28f864913ce3df2137c225239204d2112c22504de459c13b8aaa83db07b43b1427780ba160c27080ad041a00dc8b381750dfe114c08f86010102006c00b88a106620d641af827f0e7e1d94333838907262f82137d16702690896112826f1556029c8058bbc84df02b415f82f109c201742c180390d6a1bfc229821308de17e4709811f0a9214fc305873708d6) (q (ReplayFast.packedGroup 6 0x1ad4298861b046e11945f089e713ca2fb486f8f3306fe1b4436a8b930e1a1d5c8d08bff178a09bc6054237854a08ac1fd881f02ae425c23289e713ca302c5c98087237d08b637f849d08a61ad402184690cfe014c119918902b6175c7818dd306063e4c3e1422b800a119455540f9808611a422691571b1e0f248c4815b0862127407c80711ba63fe2104cd890f2507c60f8854303e2082404580f1041b001459f42098a8607f60028bbc83e307c409a846703fa1dc477641fd800a2d320f8c46308ca30420d9c0bb06f6201c80c8347068227620d0c00519f505e615b83a30c0505660ac8543015105ce0458ab282b3024405480210ee239e2054c021000a2c5a048c02108ca2f52036c46b1e5900f671a8723148a02ec1c0850b075d0016054800504ea138402e8583007a01b404881b301f6289c5a74091807a0244036800500ba160c0ac8a01208e186a0acc0fb1452289c02540fb889636d2048c0a9000a09d402e84631b9501b6002802100ba369a025c03f010a1074234844d22ae363c8c4849d01f2374c259403d800a02a41c14005820a0084025817301f605644a588ad0c3602447ef828f00da001401e848114fa2e5c684415982e603ec823802102e603ec02580a901e239e402d802114aa041402e858303e204140798021105e397c0ab90b5061a058410440fb82e6012c08280a9004204d40ac8f6712961b543a48fbd0c36279c0d080fb17c105ce02580210b0607f40b9803d02f20a947b386d70c2e001466a8eed13aa06fe8c78ea2800b3d9c369841320a6001436a87490da21c347de910d1e52463c3ef8e2682f300f40108e79007a041402d805d0b0605e408b81ed04fe008466f8e69005206fa0bcc10501e600848c781791cbd08266a490dd1d0108166918ea883e3045c5a7827f0042186c734802b037d05e60ab90b5061a05842318d4a82b302a4074c02117a9012e08280210b061124225804b1fbe03a4042803f220a3d7430d85311296295473484691b1e4624305848701f241fc25940e9820a02a4010815917a9012e054817301d2012c12740e982e607c4225805b0b0607f40bc81ed01d21cea0bccf670dae185c15284490042160c8c7817902fe33544ea8ea282f3463c7b386d50e92112c08285831f7a0bb47498d5308d205e43b141fd815234c20f8c44b020a02a4010858317aa39a401e846903da1d8c73c817905da35220b9c105015203c40ac8021194903c62708ab2815302a40b980f10116013c010805d041241546d381b3915a32f2078c08b02e603c402741738152009c0828173230a203c152802113a505ce05480210892142c08284bb02e63f7c30d894b1d020c9c66f4173889212ec02d802100ba142c22581050b0606cc0b987631cd106ce25d805b011602c428580490b06299c0d98467129637da0d9ce6b1bba335c7338267200505664a5861a815302a402e8de081e3016c224844b1fbe03c2054c027004204140548465230a203c40b82a5054e058c73b8e1f1a8a11ac26c8751170102a62248105004202a47ef861b12962a8a054c4490896016c05480f18042017404580b10b0603c401085830ec60c0473440f188d6416c24240a980b6008423280a88043056401080f1041a27140f8880916990086078820d15260082078c159004208b42c1810501e20a9c233880f0892112c232817f1fbe3b0c285876282ff3f7c77640f1804208b4078817f020a009c0d99185046d06ce01080f102b211247ef81fc82ff008407884651c8503c62c1817f02b20afc17882830a1608b4082802101e21d9c1b984490896093425d8d5d133633ca078c583057e0bc40ac817f050606cc044804500ba142c25b822d020a008451780f112be1f8c13690b5101e2a2c657417f82b20b7c11c415980420564116822b02fe081469e813b124908160f8820500420564116822b02fe393c1d58ccf029a42d411bc50b1c9108160108159040a08ae169861a840b05fc2488e42836f33441938e4a8307032c753417f845a056401081f1030608ac11b817f12ca4104285820482ff08dc02e820d02b207c40c1822b022e0afc1788089045a0414010817f036e42d422a84cf099a076c0be8a1d0a6214dc81388c702c6285211bc18300ba134c0db82198a1603c20dbc05d041a05640f881830456045c044822d020a00842c182370aae09c42e085bf14961d440db866f07a209b4407826b053e11dc10c426d849a1f8c85a426b901e0a7c2c4424d88963af211bc50b03b508ae11681050042009c25d8449102e05840b187231afa09c44b28a3e840b42d44928d7881e303c47eb41db809233ac75490b51a2607147074183845a0564082820d004201742c18205022e08ac11b81db0472155c2e081830c720f7c1f688d911ae19f42c288dc846f08ac13682bf05e208b40ac8105041a00842c1837b046e08e483d829f05b6203a11cc1a7004108de234844d2312093411b90ee845701741068205022e07c41168159020a00842c18881107e08e4234844d231208ac1718eed047b0bb46be423980420174440822d02b204141068117107e160c16d8465101e2e1c36c85870306235a115c2bf05e211a4226824d001e11140c182bc840b0afc178822d02b20414010802700ba010c135822b040a11242328daf102d081602e82bf05e2010c135822b04da) (ReplayFast.packedGroup 6 0xc3616d8478841711b401f841d089a056c8ab87f10bf23e2485985df0a42082c4068810860f00fc20e841b22ad08ae11586fa860341b47a04213a392459c10942db84ca0b6c0d38c1085c72ab4082811716fa2d9413f8151092e000435e86c1181a1ce43a484e5185e1a5c2888c1885b709940d3846318050aae42b856710a10a0e320863b044909be8978aa509560d2a136c06d02be1d6c8a44267800a303c557816923b210ec2548d8f17e1093e23984d9215e3cf20edc14d0341069e3538467034e0c5c12741a788ce076c0d3821d169a058c6fa41a783b6069c233813b1c0e0f9428590bd1de9076e0d3826708ce087413685bb05e22d34236850b004e414c35d873d1e2204148c28ebf151a35e48178f41220e021c2ad855902c212a40f0872312be25dc5b781da84db00145a98105004e4614135c50b1df1099e0d3846908ce0bc4703844d07ca056c12786510a160e6c2a2826715aa2d240a68169131a41bc37880470e4a46343bc426784d6021c1d9842f008a099a135d041216a35e2133c08709a60ecc74c90a6849f001477d4239860e1d0c493422d88ca3bca115c6ff093a114c35a803908da166c029815b1cf620341b381cb00fd08362dc851e83fb00143a18d61165e041420541f1800a07b62328eea831304041f88ac683070014777416b9a2a060c708415f9c2632ca095cadb02022b5a03dc15f08da11346fe812b02b61274494403d8086128450c803d1ee1017622484bb0e75013e227805308e2110c1ad84872165008650c87331ee1001602e802100f609d4045804f02ea001202ec05d0042339c03dc07b0a86001602e800500422bba03dc021000a0174027807b08ca05d454e407b80ba0084232807a81f313840aa893081d30fec38d40a988d60622048c4c912dd01f617f910a804303e4010805d0b060244045803f02d602a42c9917f01461ad437f845302ea0a4413e807d0a5e14dc07882b7094e121c07482a5112a225c44c8439074d03a601084470c3502a604880050152034459f40a980ba045c04880050b06138405480e902020794000823908d607b47ae844904fe16ac2888b5083db00fc042899f045a14ec85d840d049d000624b8151020237b400081a083cb00fc20e8b4f22ae14dc0f2416b81f202442a1816a83cb178c253416b81f202440fe80d1041904d62f08f8881d300145694091812205ac23581ed026a138407481e508a605d44b8868b0c361d445f68891178907960f681e481d303a40f6c09102d611ac0f8822b08a605d4345875103da3ccc30d86d1005e0964363870d011a46840a68cce83db05ac23580910456114c345875103da05d40f88cf3029a186c3e78e3084570174010800515a6045c05881010413053441f41f183da0244010816b08d602a422981750d161d442858e6503e200b40a682090d8a11945c7808c8413008478890a91c4107c60108cde83db024402e802102d611ac0028583089a363c0ad84ad03da0a940f880ef12e107c62268fdf08d6363c0588209079213e40ff8461056e2bac2b641ed88d629541a68dd30d6a2c5a0b5c09100ba05ac09a84e103ca1bfc0ba84950c362dec605887f006206820f2c005155505ae2c18021012205ac37f8175046612540f281ed1e66186c368802f04b21b1c386808d234205343f1813b199e103c65441ed87fa33cc0a681a11d7907960b586ff092a008466f802d029a3a040d0c1010c2105ae2c1805d0042024400280b1022e06840f28239045a05a46dd84650da21b5410686c70e921d5c52c81ed0c363f7c29d816b1cb6421c2248a0f0e8611620f6c02f04b202340a685ff1595079601081e4834311a42268d8f02b60f243b685bd0736147c1e185370a6215ac800883b0cde0ccc19e8f531fa2108c3cb40919a62024423384650a163bb20b8c1ed0ee902460b880910b0608cc0d0813508ce07c479986d50e923bd41fa8d1883e33afc67a81691b7605342d041a182e2160c119809108ca302c6dd822b0daa12ac3a48b7302a226320b8c005034205c409a4091812204d40f8850b00422e020f6c0ef03d907c604881350042160c0f8823319be04040a68ee1009a41bc2338e8283e300140108b19154105ce7f782bb02b30cfc198811881f305640f8817301f1062641780bb069232fa0b9c267031205cc2a1820c84cf11ac133917f01461ad422991b284cf0274417803b010a00142c181cf133e08b411b90c5049f0014595861b11222c2a11bc46b20fe155c1c5879104961e0a116c0051389073e042846b20fe00ec20e91571b1e14c44e1860a831320bc2c1816d0a86001411c881f045612ac58e416d88d211346c7815b0eda012a07cc1f102b2073c00280f902ea415459f40f9813a04d4152805d0b0603e43b886b5045a14c40b685111d6e186c11b8ef082db01740b681691b76186c83986d10daa00bc12c86c70e921d5c0468a59027617fc6ac8e2f03663a4207cc135054a0014010805d0b0602c410480f90312142c59f41898086267c00281890976112411c81691b761d0c36a89b90e92406c52c8b1c847300145a3423784b2100424741cf83e2073c0ac422b82d243946dd41ff8112155c33741cf89c20a94002802100ba160c11581cf02ea3f7c15b80b10892113423e889b0b562d44555851103fd08ae2c1805d054a1384115822d0dfe))) (q (q (ReplayFast.packedGroup 6 0x121c663859b020605440008c0d1d7e3f7472541039c8a30141d38eb88133030408080970206045c09b8085007e11b40dd820d133e02640a8849705e6086c75381311ab62b84014844b03ce09dc35d8f11205e451c2ae8d3a826300fc042918f0106234c2ea8e1308fe3d742fc8131094d026675a8b3d009a112c3df90051ade1b0c35d86171e221cf48a38099087a390414f85410aba2b643da859d07f6097c70285a505a9083601f8101083a455c2fc84951c2614fc77381510436463c75341bb812e03040818137000206fc106413189161fec4c58cc702620fbc0c0834303763eea106c73b022906fe000803f0202113420e91570bf2384c253853f090e1de4023906f029e06fa09bc2bf016204dc0d081bd0a3e16e478a844908ca10fa0dec4671801068610683c8826f000428f85b91e2a0f2422481158e863ada081c0c1064e030408080970d6a1bfc2fc84a70912122c24381a102062da40be834d118d040e2cd8cc70d6a114c08082bf010e13c409b8115057e092415088fd11de23fc25f82971202040c35686a1060904de64f8223026d068606086ff0d6a17e425384870b3606845b49059020205a40008301036f119c5f441a188321bfc35a85f9094e122c2f18e130baa0e6208ac467178903060608117037a04542858097057e08240db87bf1af205f401f8101012e0afc0d083aa836f04045a491bb15c906860be80970f7e0e6c6bc41158a16030404b82bf016206f408b8101022a134c0be89071081045606081170202025c15f80b10f1206f4236873308c204541508b0d036e2f1a08ac1bd0182025c15f80b1034208740808255022a128a12ac269155906f60608117037a142c04b82bf041205f401f8101057e0954130817d0202053c09c83ab1f6a34ea1d5c38519fa34f2130c767118d09560be81010106095410f817d057e09846bb839b8092040415f8385018e463c30d4261810a26cc14a4209807e021423684d321aa023c3998294837b142c0608097057e02c408b8101037a05f43b38840837b04042698cc7037a08245e241bd8f1211b42698461054221142c888530a2e20fc2d6814d182906861e4858f073503062a1850b04c2040404b80c1034206f460884b91af906f60808bef1d7e357c0a690bc8343114c37f86b508da040404384d30e66118470a81bd034201341d5906f029a30421d5cc0d17920e9e0a68fdc81831bfc35a859b0eea03047b780c302fa241c3d542618a86142c130434d88ce10921a5c1690956256a130c101069611241308097069a05f41d387671e821b4437384671726100c60543a78a2e1bfc35a846d074e139c66343a7807228f415f891b063e00e422481690716068470a83a90b4617841d941a18932125429a81a10ba217740f0438b8fd212fc3f6434d8dfe126424a86b50892145c2368101010e134c66384610ab638540d0804d20b241bc1a6814d1b8d0d360b4906520061b5460a87491bb5098623680970cfe166c029815b0a8a1db435a86ff00721dd47b781e100fe03047a987ab03a6109413087ac8697150c285834b0e8641621a5c09708da04041a586b508a61bfc24a8499069a05f401c838b1c2a0ea42f083a70ba60eac04485fb0fc90eae37f846d07650e9e15f821f04920a5c2d187ff07650e2e0be8499092a14d40d085d10bba07843b387e4869b021c26984610ab638540d0874308ce27844f18f5483430d34016814d0342298c5328f54869b276c4ee8f54869711b433f859b08a218242a2876d0dfe07847b787b28683118c56742db961a2cb47a48afc84370fec3208196834f100431d8196818311b405fc4510b3602fc1b390a50435025e04b80c10313001474540c185b6142c0d382db0182073404b84bb1c0e112466040c1812e069c1a582db01820d340be811703120d041c2c1690a2e0ffc21088e4869b0d3452a803f01060e0667e829486832c546a387bf19b90a56236847f0906441441b83b28183025c1a581a708da0b6c1a084d30e660d3452a8e5f20960a5472d80c1140626dc4128a528183134c23085590e660784060882086830d3423684d308c215648c783410702112488283839f123d721c0cbad13410d2e2a181a7812e069c5ea409784ca025a1a3caff0f7e34ca04bc097034e0d160028c1281bf11b404384d30e46291485181810eb20d1c24d80df0d0a145c2fb409784ca025a186c1051081025e18b82db012e420404b82db1c0e0c340d3843e86672aa43a18aa48043128423684d300410c3628582da84d300a48c2850b1819025e18681a706b2045c16d846d0b76145c285834502fa109404b844902b61eac13483b3085a23a479384c511d9025e2128359022e44bc4ce809720de1b543a48757032a0ccc5c5813916e50d1616d830d0a16069c1ee834106890cce4ce844b09562ac427b86910e090c360d38359022e0b6c1868333089a142c0be842511cd0cce0d382db06660d2a1acc101020a2a6a1a5caa51716426c5b943338a161d0c5548b9121362de2186c333061a2fb4285834588da021c26984610ab61ccc134844d02b60ecc8ab915f001e01143f884431b2224dc2594333861a0ccc1a0d0d508da021c26984610ab211340ad81e10d0a455c216864f008a1fc2199caa50a162dcc0828f7f17d50c3621b852a85b70c3416d8e78864f114c051820d1e29) (ReplayFast.packedGroup 6 0x2e404a8047012e2d343b88453026e05fc0968465181904de11581bb01120daa096cd41196d02e60238041012e0afc05c80850a861f7c096899f026e118c1084137810a0a547b0412d808e025405c87df0a86025c2318e07167a26fc5908b0700f604b456f40b9808e025c15f8137016202e4106c465041902e611c821100ba00840be80b9066508e670381a0845743fc11541378ee2118c09b422382c6288205cc2e1017102560238097012a00ec8c7809304f208e41118e4f020a0952111c097008e02548c7803b044608e4082850b012609e412a84631c850956081861a8473025411c82498a862d3211cc0950a86088c2858463167d088e04a80470076024c13c854321d6463c04b820b04460b6c08282390206392c7838e32847337dc6a08e0e8447088c2318249020a00ec04982790472040c7208f071c5d092601d854321d6092211cc03b0a8643ac8c78239049300ec04982791ec2021415f8294847338148ea8df28447463c2a1803b0126090413c84630c36088c5838b09160612ec224874284170214703820a84470a845d58fa716521adc0b48fd884232cf402e8743164d040e0248102812b02542328c1108c60252106c097057e02c427081a107ba10fa0eac26f1551074e01a8ea113be20c204ac0950db2300a0dfc4670471025604b82bf012a02c40238a190976381c224850b02fa10fc1708a30817326d41ce8ae0812b011c04b8771012a074c0df8c05150229fc6b98eb91a5a3d0c7ee86d11c8a1b1c05c89ad1c1200bc04641d3812e011c04a84530ee211b437d805302b606fc6028a7f1ae634b42b081631c8a0a8412382d1013506fe0238771026d06ee37f86b50bf21bec22980530dd618642cd876d1ede08ac8d681a783a61eb440184c90ffd025637f849d0d6a17e42298771057e021c05d8807022618641158095034e286c857907506d2291c53087d11501069e04388070dfe1ad405d811308a6010c23681a71c2a3e242e9860d0a420bfc2418708834f201c037865b146a116c2d1409586fe02ec78a85b91f8a147c50d89d120ea3f0c04a8a86822b0454773419b88fe11f443b41979e861b543a48b8282c302ec1e383bd01b6066c17a406f8176021c0218273063a2af429a81b500de078a081c201065a4742060c29906d6221a04acb710a09011e04b8047012a03042858543022e040c0b083e515aa342c67a82ed195642bc668834f1ffe332436a918f0e923f320b0c085020624ec1a081610a2234240cb844b19e5065e8828f5d0bf2197c0828e59120a16b4320820c82c30d04082844904fe14442d68d1c820700fc042846d089a10740ad91570a2217e470984a70bc6122424387910e26110418385950a12058468c8341020a06ec3788f11034e1912060c095008e150c06081031a262b5468590b51a82055c67a8ea9231e0c1a081c0c1012a011c2a18197037e040c2318d068207105c3698727226e040a0dfcad11a822b2a0cbc0c1012a025c0238543022e00fc042846d089a10748ab85f91c26129c7c48489090e331c23084410b2e0d04082819702fa329c47181a78542333a0cbd18f091612244c58f872109030604a8097008e150c08b803f010a0afc104817d0182283468983e515aa05a41c283810619030601f808508da069c4cf85170182112488281970896281c1d9419793620eca060c0c1020a065c68b874319f1069e01f808508da11340ad915708da282c1d941978b5a09fa081c46319dd025602380951a31034e1088b7319e22b2c0aa810520dd03065688743159502660438612812b011c2338b7a809f114c28b86ff09321ad42fc803908da0afc3ba815b0b36014c22e876d09663dbc03f8cc7009e24d40ea81d301a60dac70b87fc80c711b482b4047812e04040608099012a040c0d38151092e0bcc2a18117037e384c288804700c63d741118401032e18fc754918f1f11088e5aa8ecb0896088a031c2f302a21124111915b0dea2d3420980490052018a111cb551b0a01240148063215e1aec4cc8e54808f0214239844d083a17e42538489090e1e442208779060e1654023850902c20a040dd41a7812a03047764103812a02640608101012e0afc08181510262054435a86ff08a617e43458511094e331c243859b034e456c72a8ecb1fba30620d3c6f11e2211945f78fff178d040e15f8c05029a040c098c117016220fa081ca7f0d6a1bfc2298e13023e1a2c3058cc70b36040a04ac0990182040404b8131010a24ec2a18117012a054424b821b0a2206fc0d3820c843b236446a84bf11b618547b688cf059a2322106ce13130608741068382843b463c755420d889211fc21382ab04fd06fe882847f1099025604a81010a221cec13f85ad1de1025601f808508e60404226841d02b6455c28885f91c26129c2f18489090e1e4438984410ef20c1c2ca80470a1205840dd8463012906ee0ca918f1c2d02563788f11012a0a8472141318132030404b82bf026202c408b887f020220fa09bc467180504c635a86ff08a617e43458511094e331c243859b08c604c40a68b6913162f0c7bd8be8826304040988467178504c612482a10262456c38e87308263119c60440998182026409881371dea00040df8b411fd63ae209bc097057e02c40d0821d04720b8c6024131812e030404c83270d6a1bfc2fc84a70912)) (q (ReplayFast.packedGroup 6 0x21c35a86ff00da17e40af84a706f6262a060c05b0032025c00280c1159a463c2a1812b022e031c68684631a3d031e15f82b7000a031c0a8800111960a8472640c79686391c7058049018d0176467848300b906d60028ec100023aea0cdc16903da303a0bfc84b109e12fc42a414b9df2119c60740c1800a006402d80970296059c08082bf018204c20b3c2b102a2301a0a5c005027734342328b7e8183201c02d80c10d6a1bfc2fc85d51c26129c24583988267254c1cb81690562303a060c807010e28b420c86b50dfe114c01c85f90baa129c245898b09e20dec1bb8181222a0bfc2f481cb0f0d017646c805d059a0b74464405d91960b1446c405b80b61c3c285805d00b6150c08b8005003204ac8c78097057e05f405f8841118e04cc472851715f6237c060848311d616b41618d1f14be360a099c4010a2e030669081391b0d0176285851700b6025c15f805d126a27c453c8669077a140202ec097000a006402d918f0a8604ac56685170182100408b805c818338645ab81031cad017615f8acd056e2ba447d405b8032025c15f805b00ba142c0be85170266001405f88590182119c60d85ad033612ea099c7710161030660b813b1b0501c628b8483183616b44b0405d80b6025c15f87230a2e01c402e8fc280e3142c00c8097057e016c71a82b709a6428c28b8723000a29244e68759145a0e8c14b80f70bde01c40608401031a395c1508920818325fc261898080e30afc15b88f311de1004453405b8032001403d807100b60fe400c8005020203046c1882b04d50306002801900e2040402d83f9018101c602d8019012e0afc00284d30a2e24d41b090090a1601c4080807b96fe119c68f4071926a134c27083911ac627c48cf81330cd20ddc1de83bf0776108c1ae868f074623d447088f711f2179c0b3861e80b7006404b800500e2347c0808c17029a145c02d84011dfd01c600c800500e201ec285801908ce0466002809502022e5485e8c0e8183142c04a80bf031e1bc42338b950ee6303a05fc16302d235ea04ac14d02722e52038c019012e001403d80710802145c2338c1a80f7119c5bf40718032025c15f810100b6053403880b10a1600640028c0f02d206543788f111e822fc423480be80e30afc4248b6702e604644498951233e01762858a2c80b70afc42f88cf016201cc0b9804789060e5a010c1570202125c10d4019812e0afc04a80190172025c023809500ba006402d85110042093c28580851ec2199401d84ef08da11fc2419105092a129424e8e0d00f604141128a251dfa086c7784021812e025415f801900ba016c2888e170162008202ec019012a11b40238097057e017412780b90a1a144470b8543029611b428680850a22199401d84ef018211fc2419105094a12740388e0d00f7094c303850300f6267c41040718cca01c44a240c18cca2e6c45540b98a22108203dc50309fe1654220407196aa0a0c5a2405d803202540238097057e017405885111c2e1084010c0c1215e142c010405d80ba0afc3b886b508a6144470b842100e201ec16c893d0172331c2ae846d090613e427d893f0b3212fc7c7894280f7114c2888fa500f63852038c2bf08a614442108e17114603043028cc7115213e425f88a480bb11b415f8e07089a14440ad8e17084203ac115893b01620f240388c2100b903ae17387c681830afc06040b9857e0dac40a407b857e42bc1b58299110e01ec0ef898080f711fc4bd84bf098a13244bf897d0efa23ca02ec36f053a0afc02e80b10a22385c8c5405d857e19fc02985111c2e108402e82d912450176857852880430b6442f4019812e011c04a805d004202e400c807b0e1e00ec08280eb047a3ba2075c10500b605f475383fb057e023c075813d04c220e40b1891081d7118c6b7407b80b61c3c75382bf00f603aa09ac7491f7903ae082824d0f7a019c36087491f7a3b9a03dc03b012603ac26e845b0fae12742528f61017602144cf846d0fbe168c4c78f55036a386c2968f5d03ee120402c912d01ea0bd200cc097008e025402e80210e1e02e475383fb00b611b4226841d047204d403d817d0076016c04981d91256110c00c80550ece289406d8f05122101ee01d90eb00f504de23f8f60825b04f44888839118d02e6023802100760174082805b012a025c0b48417216a1b4c36a87270e9243ac89b819507f602e4749820b00f6289205cce071d25008602e805b012a011c04b82bf016202e475383fb047205fc126812d004204da0bfc05d00b6083209bc1bf180104b602d8097057e02c40be843f025a058c2338c38825b016c15f886f17760c3205cc05d00b6025c15f80b1020a02540b484170da61b543938749226e06541fd8e171d52119c28b81a117b501760968543168e011c05c812d026a150c02e82111a822ee209acdfd083a04d4105405d8a861384703805d0e862caa096c0b9012a011c04b82bf06de0a74096817f168d04b60238771025a04dc4938c0c826f118c0de412d812e011c04a81370dfe0c7c3b882bf01720a741b781b71d5204b41fd82491d7106de04b82bf012a02e41b7829d008e04dc37f831f0ee206ec1fd824908c606da124c34b09562d744bf41bb837635042328bda8377119c5ef417f857e02c40b4886b02fa2d740bf888707f60f5a0bfc46d00c6194a05cc0b90492) (ReplayFast.packedGroup 6 0x2c5a03ac07100321544043846d08c2134c82e80751d4e1cfc85a8b2080eb00642a8808708da118426984db0b6a449482e82f11ee63ce47e7824116262f4473b8cdb0092400a038c01905e201be2a8846d0b6a44947b986b480bb154408640219212300200cc005003200840c184631df5011e0028d751c7e065c75d4041800a2d0c02d8eea80430084020805d08d61434023406b857e0adc1fd8ae7161e0a8438d404780320104010804700d60174037800500e201ce0a78bb080e3025c00c802109c2011c035804100ba01bc1fd8005025601c40398cad02c6293c84c4073812e0104010805d0032011c035806f07f6001409584e100e246640028d7e80e300144e38b5315ce2b5c0b1813d016a063c37986f100d204947888fe9161e3d0c1a3820f165d01be2358005164a35543df850d19d9017603580470042010400c8097057e00140be80bf00ba0fec0378f6100e2041402d812d1af501c6002822315cd01be02e8097003201040358005017e05f402382bf0256045c1c28c57118d0176002801900d602fc0238041164a3a9c02e843b1c0e3a52035c50b008e00840208019012e0afc00281cd0256045c02e83fb00d6053c68a805b15ad01ae4678517084101760028047003200840208b2519da3a9c7f583cf1d29011e2a18021803200140108047045a008423380478032011a010c50b00ba0064020802123ae054c00284671df242d45a9405d80320d1202dc10502d2105c8358194808f001403540218042010400c8097008e119c0028b9504462f92023c0051d52088c6c14035800a04645bf40218082006404b8005006a016c0108047045a00142338047982e301c5f2864104be055c023805d09c9011e0ab83fb0e9a1d3c39786f9076a1fac8bb4021808e305c6038be500422dfa02dc50b006b0064002803500d6011e233822c806b011c020801900b600d405d8723139a1a8c06d8a2d01ea40d40e487dd00f211dc03f405b8032001402d8071182d016e23380410032025c0028b7f17ca303c0a78a9901de2fc2023c05b008d017624a86fe80b70064037404780320014023810b02be142c4e640478082006404b82bf000a05cc3b5805b1d4a1cfc1fd885f00e6011a02dc05b0a16025c15f80410ed6006420c805d00e3001402080190362025c2338ea91df203bc54c8ec880bb001460b8be5181e0fec0b4807080b7142c0208019012e001420c805b02d2052a02dc2bf0a2e385c87b40418032025c002805b00ea010403d918f1ec200ec2a1809304f2030403e809102c604fc063817d1fce01740828d2680bb0afc02e85111f85031e15f82b7000a231c48681050e2902460028ae7020a024203ec0051686041403e40c18032025c15f807b00ea00ec0498279056e150c7b0918f0082016c00280fd227246f40e8836300fa02440b1813f121a120c48582c3123102465738d33020634fa03ecb431c16040c723406b80d6057a03dc01900b600140af806f88ca0014035c463182d010603a805b003202ec1bf80411ec200ec049816100de036c1e683c114360bd4873820300d501be03a80410076150c566837f010e00648de806f143601b42b182350a46107406a406f808201d47b08543227200ec049816100320dfc02d86830eb20bd41e083c50ebe3a74035c51f09061aca020c0750176016c00c8097057e010455e806f016201ac87d837b08b60bd403d871f047e06cc00a903c80f70fcc0bd8343057501be03a8041157a02ec02d8019012e0afc0028035207a036c03782b7052e0e8c035807b14360eec03e815f02aa2544477818d12d501f615f82b71242248c15084010a22395a03dc019012e0afc15b807b124223bc0c6847f12d625b4357809080df02ec089880706f606cc17a85d303721c7c1f9807c80d70afc14b83a302f2216c4a881551569010603a837f0176021c00c8097057e01ac058806f09b2286c4e890fb02ee20d408e838706320304020806d0ac608d429181e281830afc14b83a302f2221c160887a80df006404b82bf00d644e48de82bb016201d402d875905ea0dec037807b92a2119455a406f800a066c436406b80ea0dfc04380190d6a01ac26c806d21f641c2035c6ff0d6a01d401a880706fe02ec043805b0032025c15f800500f601bc035860d21be27ac0aa8a8480df1bfc06c8453100e074c2e286b10d520f641e9837b052e2a5c037407b84661bfc7b786b50bf2114c01a880706fe02ec043800500f601ac30690df036627ac5348fdd149901ee43281d310c2147c356838880eb016c00c8097000a01ec03a80c11a1a347c6568163027e3f6c0c8812b22fe164c3cf828b19ee334c5d58cca8183016c03d807500320014060846b018e04c48818d7e826337545a140c7810a1e7c35a86ff0bf2384c44140c1800a0064060810100ea05f405f8543022e231a060c151027235d203ac019000a04ec00c80050286025c15f8101026201d4060883f0d6a1bfc22985f911a2129c24384830439030623582bf028604c45fa86b50dfe114c2fc811f0d16129c24385090a22056433e4075812e0afc00c800502860404098817d017e2164463830100ea01ac039817308f6120c0da844322f604ca03dc05b0032021c060807b159a463c136407b8032001403d80c100b6006404b82bf000a04040b380c70261057e5768ef2818f)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c1c7801706520f4a07ec3931d5503d63c5846d0aa203d423040f98b96433428384ff0a062e845db83da81eb13e443140a982c605a421284651add019e28580190002019c28b811708da16d42a8817d014202a4058842107922e84063c46109d213440108578815311b42da855113d202a405d8011018e0354275843481ab2a245da90f2818f13ac8ab40bb88da154427440a9857e0bc42a8846d0b6a449487a85790b6e14c429b81871076118427684271e2e44d40c5881d1ca50286000817d003211b42da85510f3a19740588579079202665448bb50ece1e341d840678032154423685b5224a000418b80390d6a114c0ba86ff0a6214dc28b8f170a1612644f484e709d605f4399846121ea005c01282930652019c2f2807d15122ed418f862f10460e2c1e982fd02121ea203ec6ff08a60c5c880859a80430084544406786120c2c197833704520f4a012c7c905fa1f92010c31505520cf47a6400180320084012803f21d200042028349208e275c2a180a9000a02ec0c4804107d201e40698105000a0264033802b0d8204d46f84079800a2cbc6a08b4a80030064012803f21d2008400280790142045c095837103ca000426c846b0ea202d4069807d01aa031c68d40d987f6091436e40c7800a401435d80c71e223a547ff8e2a81ab001472f8ce1018e401203ec2b7000a39f4752807d1c8e2ad414781f2816b0adc56b8b4316362c3c0a882a11195000600280b50312034c02080011a2a350467b4001800240140638ea68083001475283fb0081031e24b81510d7a1b0439c80690e92139406783a5185d028603c8019004a00fc8748021010e02840ba86b50dfe114c8bf80a300ea14dc2b885750aee047c13e848b0f22147c15b8189018e13c404082151e4a0b941988f64818f3fbc791876b0bb101e600c8025007e43a4010800509a60dc403c904721e2146c08b812b079e031c6cc80d30a160262069c44b1d89031e56b8b25119a2bfa05ac00515ae2d2c0008b4281330124002918517323a141968e4c80f3150c012c0210136142c0028021004a006404c8267016a02ec0f88d4100f102ee0218469089a37f40ad8d8f086212743b68b9e816b0084012809904ce001409582b1016a01e4026906f03d902d601080990032363c3b6844d08d2056c6c782f9001e111405a845b09b6427c25a915f0686384c2a540b588d211346c782f9001e11141b3815b010e19bc2a9852706860cf425981810b9a0e6204cc0190132415401e4099818200840128345000a006408b812b0132001405a80bb13922d8454740c186760cdc0c08dc2817702d402684d3000a021c05d80c1018e1974395851708f611d46d5864702fd031e00281b120de2d2c68a8e11038a3a9a060c0b5009a134c002808708c21d4486c872b03621ba48378b4b1a2a3a9c1268c648177396c29d90071fbe421c50790d90362118423b883e816b0014762409980320084012844d1fbe02642aa846902b6134c0ff80050256045c1a28d8f0eda4364217872b085a003c0b586e9213a15c42228169095e23843388526804b0094010809b868a01ee002814480f3119475d40258a1600640108005004a05d437f82330ee2125477b8071800a05a40388f411a360d7c36a4071800a33dc1fe81da804b0d14010c087003215442da846d224a118426d84d300420e440128ba9007e201402d806f086a455c4cf8b9e80df453c37684a680b71544043846d08c2137482e85b501760d24896805a804b01c4232801920ba1544043846d08c2137426d84d300e200840ab806f00f216d48928aa913c23dcc2bc863700f626745f5902f0d761d1c0f384e5004a3e0203dc5b50aa215e4226915f012e453a03cc019216a119400081d51536113404b406f80de11944f2407180420e4400c8551010e11b423084d309b6137482e80911dce00640b4807b00e2025c378873f131a42d456740718b6a3c44392809b09ea0a7c335831a804300642a8808708da118426e905d0b6a01c405d8021105e0d2401d912d100a016e17a839f075d008603880190aa2021c236846109a6136c26e85b5224a41740108043016a025c224844d133e3dcc2bc805b1d4e195428f405b88ca1d0c5ed8aa500f2195402d82f7179902d6403806e804301c400c8551010e11b423084d309b6137482e85b50122025c224844d00f608440108eb5004e0ee482940978aa211b42da91251e2a3df40588093857e0bc203dc449089a01ec01040918aa2021c236846109a629ec03740798aa211b42da912507be0a1c7e782a921ea17cc85f40718032154423685b5224a41740488071007e43a47538d410002338c5028f73083901c6048807900e20afc00c8551010e11b423084d309b616d4892905d0162121428f81a101263a9c32a9127173e10ac3d340939a820004069409180321544043846d08c2134c048803f21d23a8a048c07900e20afc00c8551010e11b423084d320ba16d405884850892068408a407b8e862c9c0828027230901e600c8551010e11b423084d309b601d635a86ff0a6e129a038c01900e23e641b88e5e80e301c400c8551010e11b423084d320ba01d403c8ea70e7e42d40008ac880f300642a8808708da118426d85b5224a417403c82f11ee63f3c5e9407980321544043846d08c2136c2da912505e23dcc7e780f9216a) (ReplayFast.packedGroup 6 0x14e2a8846d010a118401f85b5224a113420e915714da3dcc01180f4809700046e580010032118c6e240418032000402040358032000401a8ba9008337142328ba2806b150c029402184fa45fa00cc019000200146e640198a1600643878001006a00640258209008203ec6e480011a5601240108da30d9e1982020c46d089a056c51380408097099400c40358032000401a404188da00fc04283b322ad00d62a18aee803300040028dcd0a16006401a80b1000211b402985510b6a3c5c81583c90892010469540358a1600d400c80010096009c23685bb00a61544142879d2056372430d894f1b6234ac02ec263008d014e01a80011901012e0008aee808f452c80940419b9228ec6da4019806a010428584530a2e1bfc6d584990ee211b401c817d003215440ba807d09ce0c7c2308f3f004a01c417e838a8033145c37f8dab0ee2000400c895d1b92000469584ab135632f200cc453062e1dc437f86b5000234ac01c877500a6166c2548f6f0186006403f8207034d010601a84e10002024423686ff0a1640ac2ac8087018228ac0f0403580022e8a010c001197628ec65a4019800232c44d58da48003001400c800100420174033806b00e60104277846b1afe058c023813f006a041407983010892034c3158a95009500d61b8882f010a027400289c7139200d40e78236808f0dc4417800515062a1473e8ea50096011a020c00506e220bc0b68189008201e408280d301e635ec6a08d6080e7017404d806b804212ec09b850b0042000402e80670032415425d84491c0e01ac00280bf03fa38445a5802f1ea101ae02e834480cf150c033809b00bb026400c855108da16d489280210a16144404e805d010a20bc8e4893b0a06198c18d81fb21ea15e413e91552381017600c80990a2200844f4850b00ba11b42da85510002001403584d509ae13ec04b81fb0b321124226847f10ba153479c85790b960f2c2cf80e51d8d01ae28889e90086142c23685b50aa2417c0398f39086215e4226847f00d60b6407c4073a0be010c288850b0aa211b42da91250a620284058847f057e10bc17890df0c3a0df433c82d900e61f643e987350f8e0f842d840a18a62417c00e8043013a154423685b5224a3c5c1e48427152219e427f849321f23762035c287079601ac5d0409980ba006401080010132008e2368551010a11842da91250566177c04e91c9105e00ec050899f219a432431180bd105243d413e8023015307dc7a640a18aa211b42da91250566147c04e808508c247242268dfd00ae127426f90c90c920c6c87a827d056a37bc1fb86b2804716642ce9017219207e40fa80bd0045026600c802100860274000817d00ba154423685b5224a02640588239014202a428f878d08c2267c2ef90cd0ce61a8486f85e510f221cc24684bd10e90286010801900ba0264058823908da16d42a887bb20aa145c06a8a89176a028487a911b0761026601080430032154423685b5224a0afc178809908fe12ec218842f0a3e14c486f90c90c9202d418d409980320084000817d0aa208e404c80a90a3e0f7c16c8858813311b42da85510f76145c04c40b585ae43d2039c3e7083e44ec1aa86da80bb00645d480190042019c02e86b508a61bfc04e83170a62144424e80eb00e602ec05a40eb8a62154423685b5224a2a2433c84fb1efa1ccc19c90a0816b16d42cd805709fe02d415c831a8177154423685b5224a0cdc1bc909c816b16d42a885031cc2457418d40958fea206c16487fc80f71f2c3e684bd0fa901ce2cd875d09f202e41ff80eb208901c600b801d02123e82035c46d0b6a154427e850708c21e6418d405d80ce006423685b50aa20084000805d0a3e1ad40ba86ff062e127403e8a890ce61a7426f90f50e660a4a02ec0670032154423685b5224a008402e828d0d6a114c37f849d0a3e01f450b8a8921923df419c90ca80cf1dc40104035963601ac59240218042000400c8005006a00fc04189d721d2146c03880670a86045c09580b503ca034c23f88d080e301cc6924067804200040028071022e04ac03340718a8600d60028021000201c401a807b017501c604a8fca806b001401080350256045c00080678a1605f405f88c6806b00640108001000a1ad422981750dfe03bc8c3850b006a019c24a8021000200140be80bf006a0c7c489891700e2245421c8ec0817700145ca8b7f2206301a033c0951f91008600c8067004201d601f8ba90aa211b404284610b6a449426680f52292455c3d38a10804301d428f803f0aa211b404284610b6a134405d85790042139c8ab40758aa211b404284610b6a145c07a8075010503d6244806e80eb11fc8824067803200040338b69020201d408b851113d2045408580b101e9042e4f4810b0226043208ac5b50aa201bc24383db0f21044e15f82f10aa211b42da9125075a284489f410d857e0bc44f4855108da16d489283c901f20a1c79c8a11151213fc1ed410b857e0bc42a8846d0b6a449487a85790b6e0a1c8e08531030e0f6c3d487d510d2182c26387ca80eb16d42a8897100ea1ad422986ff090e1e4433b87c91b5604263e684bf0fa90406000817d00ce2da400c8109022e02a44638101020a0d642328ace821311b42da855112e201d418b80390d6a114c0ba86ff0bb62a245da84891e9642e4399846121ea)) (q (ReplayFast.packedGroup 6 0x19e000804b1e1e459c5fd80910002012c18b8f0f166e01248b38bfb05d238ec76c80450a3236fc83286d10dce019c6b48d29133636e474d8d0101660c7425080e280cf012c0008f0f0a32321c8b38bfb062e2cdc53a8045057e0bc423680872056037c2ac83e503c23e541b9401588da16ec41e8f470aba0ab45f18f570112018c03381d70e3e3f1c39081e10a9a00548ab40678b7611b42ae851700cd012e233803588c600d4025855d011243b403c404b809602ea03cc0011d9d012e01a804b017a014403d80af007e085c8ca8001017a00d404b803f19fa018c0be81af017e112459a861b1b7a01e476b40bf8976045c195890b11be25540648c708153139c882407b806a012c05a805180c611b40448001055a146435285bb035e2fdc5ce8b8d154e3d1c3bd86d10dce100c3cd8b750086381c05487ba809700d42ae8089009643b423980bd0aca000405f82bf198e1ad422986ff00a217e434585111c1a05bc073879f014602e4281850500f5012e05e80350aca000405f82bf0df601442a18bf717ce2e7402690650da21b9c073854300c61dc40258b74817f0c5c2a18bce817b119c01a87df015d00d62338034811f1274217405188da144c0284035811e02bc00080351c7102ee00084631d9d00d605d80bd0c3600ac10083531f3e00d205ec543014102ee13280b5800239c2047c463011e477c057408f811e00042858ece8143000459a408f814211fc0478f61015d023e02280a108fe114c224808f010600045ce8bf71ffa2dd2047c001011e2a9a055c00119b239bc6d08ffd162102860228001085e02842508ece81430004022846d014210bc2188535015602bc0428543016a3b3c04280010a2e020c14a8a77143e282400e8a6a816b2cc44dd89bd076502be0008bf881570bc45e78e6d14a202140f040a18002459c5fc409f8002026e2328ece8133000469c8d4f05420914889406b871a0afc4dd8add163e2c1403583fb06da085c4b480978f7a2cd2048c0010103119476840598aba16d444e827d224a16cc02c407b88c63b5203cc02b12e501ae8b88ff080cf20f4156837504760c5202dc82f00764384147805a80b316d479c8f9d21e9015e07f909480972fdc5ce8403171901067398dbf1db23b8c00ec0ff02d2105c8358dda802705a40c9400588ce2cda000c0010026001402581448003004c0008005003a0294609401d800a004c0418c128033027428784a10f761aac3254013800200642a885b50026021405285130a3a02541e480730af1004e00c8001002616d42a8851d0bd5004e02b801908da16d42a880010a32144c28e8013003a005c00880411fbe3c5c218842f015e02ac0d481a50a6215dc06a82170102110c17882f91ff2182c19a864d206d010600c800100ae004c008851d0a26146423685b50aa2113406a84350bea010431180668083000400c85510b6a11b402b85190a2614740098011089a114c23f80890082026406a843500b23ce40838221030a0a341e682170db606743ca87a10f461e5c3c690c307c60d4202cc0791c264332009c51d0a26146423685b50aa2118431280131e2e06a402c807300d610b2039c46d0b6a154434a40598b6a0aa42a8846d224a151402c915f00d710c402180f480b314dc2bb8f9d1e021fec84e8d35091a18f2009c5510b6a11b428c85130a3a118422680d51e7201ac154918108a6189402c801280d7170c1e5806680b303d47f68d35085202f41e6830303ee036c07680588027010428e851308da16d4226855101aa3ce4048847f08a614647af843500f2004c4c981fb219a172c2ef827b193e04ba020c51d08da16d4289844d0aa2035479c847f08a614647878041050e43cc033c5cb2199015e00c85b50aa215e487a846d0aca00040c285190a261474033801100d601cc78b842f015606a40d28c41103a305402b80971511015e40e8e8d010e005c044846d00ae110c7fc833f056a0e5c04d8ef080e701ac03380190002147428985190aa216d42bc90f508da1134229847f084e2a245da8c41062a176c2588011003a000403d811100e6038c06e80d7218501ce04386870f423ea43d1406b80ce007400c80010a3a144c28c85b50aa215e429d90f508da1cdc057806b074201041438a89084e0c542ed84b105f6021c462807a80cf0064000851d0a2614642da85510af214c4236912508c21a541e481a900e6027c5e5862d066e019a04fc5b504a6297204dc1491b0101ce22685790a7603d48ab800f08861db424684b3213a0cd431686331f0a0f4c0394095814a42dc2da846d0a3214748088513232602142a886251f2e3e7489689791e72465404f8289002602640978079073e1f9c4c94081812a02043f982cb0fed02661f583f6812f0c9418f88230f6e1ec43d781eb0f71024611783251325020604a82cd058e200203cd0f322460cfc198811b035501ce129815d01f900660009133003101ae057865080330064608804b0579014601c84530a3202ac6ca8e150752043c2d78081002e014410a846106ae2c042ef40659b563c9c8af404b8a32000200cc463003101064d382ae8033119c00085191805000600280010032373201ac25b035a1d5428a90ac80330064000846d006a012c2a885b500820dc4402861b15de289c6d3802b040201240298db501f60192033d0df1bf9) (ReplayFast.packedGroup 6 0x12542724003805a00dc0b1813f1fb6013c0138085000242c40c986d10dce00cc001910f1fa6002c51b8a331c0637446fd85bd0aae092c2bd400b806e000c000804f005a058c85886d70c2e0a940108097059d000e0008027009e00dc016813f02c63f6c0c990b10da21c343738fad0066010c0938003001602cc3e283690dfa00840908583030a2c7c6f58ce51d5608048d0803b0b7a38942bd851104fa474c22f852f02fa07bc39681c312b20b2c4ab4043905e331468291a100263332019c02d006e058c85886d10dce3eb4386802108c6013c01380011bfe340459b91a100da081471d4021805a00dc0b18463004e0004051804321621b443738fad00423d846804021806e00b40b1804321621b44386802722fe090409f86e7024e002c79482a5014604842c180010066008471282b701d1010e013917f048200dc016846302c6013c0008ddf1ce602dc0108e1c805b010c0008e71005a010c0278037030a009c00084631bfe39cc05391c920ee340474d831300ae0f9408b832b108d015e01384e10425010e000805d0086118c6b4404380ba015c02780270002010c036807d159a37443ed8e3a80fb000475487db1bd501b67b386d70c2e0a9401b804f0002118c6ff806384020b3a021c05d00ae000402181a3004e2b3402e82a5006e013c0428001014645fc7b0806307f6207c2318ed91bfe340403683130462223c191889280c746dc02ec057004e000402e806300fa150c582407d857e160c01b8027010a00041a4840f0aae008458f806d103e2cca031cadd004234e202ec05700ba0a9401b82bf0b06009c0008f671296080436b80ff0c2e0b3c0318d4f105e328a031c00100c633342078ce480c720bc1a48e2480bb013c01b8027010a00046978dd10692155c0108cc500da2bdc8988dfa80af013c02b8f670da21c348d0861a80af000459a80518a86009a027c02708c6011e00090471db9010e00084631c7501060ab815119c900de0008dbd2266009a017d193010a025423685b50aa201d428e86950af100b61b88027800a02ba009c5bd0aae09ec1904005813e0014285801280371134021808f1ef90016002800119fe00043b8809a803300bc1884013814202f40008a6f005a186c0098027005a006c0238041089226140458001006e02247388a7104e2006404f880b007a3a6c6b3894f00b900660008013004e00b400d8041089229c44c28e710032027a023c0011dad010600d84bb013d00de00082d31c7100b600d9055013d006e000800519fd004e05f80c10096000476e808b013e15442da846d0002011c81580b1035e05f41e4878d0a2e031a002c00100c63b5c00d800501fe01242044005805a00040028037000200b459c89bb002611a4226815b00363f7c57b8041166605a48398b0503fe013c26984d1099e2b7484e8de71f66287487e404f805a0142020c001005a142c1134037811603040168013089a027c02580010a2e142c02380b11e2e010459b402d802603142cd802d006e1dd41ad8971090e0136285807c806f00dc00980c101dd00de06280c1002625c40b8402d806e004c3b4859b018203140458001009a00b40258dbf14e639cc17c850b009d00b601680be809b004c2288fde805b004c2288fdf0b06004c06080c502e1004e009801b818200046de40138002004c0268eae8027119c009808d00023a6c0408087005a018c04f80571dae0304000917d2006098c05a80bb166e37fc056845300361bfa05dc5bf05be380a05ac251017638ec0ba8b04811b027c01680570026000428b8467011a45f48018ee31676090432e876e811b027c040805700c600b400980c10432119c0008e3701a62ccc76c81751bf5020606a806300023594060806302fa03540168013029a00040b48add015a2162016c063005a0004040844921ae3b5a040c0bd00ae012406a80ff013e00047ef861b0196034c7db40638a16027a02bc01300c60204064814d00020c5c028805701850206031808100023ab2040c0c9009612e4000808d20ba0202046c0012085018e28580130182011c05f4013813e0004009846d00c61544815808d1cc612e46a1408d802611b40318551205616d4000808d1aae058c05a90491c5902d62da846d0fde19646f48de6811b0534000804d09723f7469c8a4b0fde35946a7825d2005018e009804b029a00047398eb109723f746b480631c75004e00980b5029a00b400080d709723ccc7ee84670da21b1c046825d1dba00047db40d780023aba009c0130002145c7724013816a0004759814d00020134009850b1db5004e009906b20c903560b18de520d1034e1538f2f2059032600081228187119476640c18a32027a05fc0011dbd02f600084671db9019e09c8165118d01460008226808f01440338001062e11b404885510f3a40ac00a8e9b035e138c02380bb23061b147888f0d0cc238dc0a38d648177098c7e0404780022bdc5998add15ea00bc0234091809601ee0008edc80a3000402880910002012c8998bfa80a30144000807b01230dc45fc407b8002012c18b80911db22fec6df8ed1239244c468040518002012c18b809100a2146403d80bb0f3a0dc45ee8bc117ee2e745c68d291e16198205dc001009601ec28c831701222fec6df8d6923921efc6804091966e0dc4553407b88da0994815855117f5))) (q (q (ReplayFast.packedGroup 6 0x33406f8ea701fe019a015c18502fa053c18988cd035e243a011c0cb01ba01ac06986e5019100367cc80010aa216d400d8005004615ec7f88579012a0032011c023000211b4042855108c2133c26885b5224a00fc84e9195008d008e000846d010a16d400280c50056189487a828f04fa047c011402b800211b4042855108c216d469a887d21ea0a3c13e80239f32000400d8005007e455c017800d818634ac051806d001a026a00dcba90003000403e40138b6a1544148828f20ce40cc2bc40058046006c23680850aa211842da801321da41fc82e851301d20284079882f2392035c02c800507f604f406a818706da02e449c40138046006c23685510b6a449400980e70566020a011c0230026006c07391931752023404791c9012220bc75380fd09c22014035809900a600ac04b40238036144c04284e1175200fc03a882f013a43ac2da85510f2211b483f9125142217942bc85110b95006e0098001016a02dc0009193015e4724059882f01c20214235907f0092017415991bf218a006c05580a901ea01cc01580e28027000403e8023017613bc0c28012804716d401180e5014a0f24017402389de464c009c05b1752008a000c3710001001e04280bc800300c48bf807b00624384823801d0062018c24f889d22fe160c045802d0176186c01a803b092e000400385ab014e004c03c4063a08e0074018917f0b060adc10b87bd15d2027c30d824312cd00c68998543003a00c413e8291013e0a8c8d0870b00f600ec03180a680630a3c30d400b8062080407f90c10015000603d818509c22d3c01a81170066112c00040d18116105423180d1000500b605e802d00050006000827e819f14640588f14805700ac7de86f703cd013637f859b090e146402680ee80c71c5c03140078626053c0188257040203fc00380cf03821b8400486c100c1001e07f87010e061b843618fe9000e4742000c00111e10406000819881fb00044fa40fb800230ca07cc001187503d60008ac281e7000461a40ed8002319a075c001185503a60008c2281cf000461240e58002307a071c00118fd03860008c7881bf000461840dd800230b206dc001186d036600089fa81af000463a40d580023182069c00118a503360008aba8197000462840c980023152063c0011571030e0008ab68183000462740bf8002311205ec00116c502ee0008c26816f000461440b580023252059c00118dd02be0008c4c8157000464440a980023242053c00118ed028e0008c4281430004623409f8002318a04dc001187d02660008c82812f000463d4091800231aa047c001189102360008abe8107000464640818002325a03fc00118bd01f60008c9a80f70004560407980023272039c00118b901b60008c3c80d7000462c40698002322a02ec00113fd015e00089f680a300044f9404f800227ba025c00113f1012600089fc808f00044f6403980720d942f68f4f00fd010e8ee8402801700a4005404188ce009a010c0030042007201dc001189500de0008c92806b00046424033800231f2013c0011931008600085ab0a2e327200ec00118d900160008c688007323c000c0030002009c002801d04ca39b200ec0270002000c002801d00963b4c0108e9700a22cc43ed918f1bf100860028021003a012c00180011da60a942d4802713aa1c5c7888f350065001600180051566007402580be8067150c5984021803a012c0018005000209d4769401d806e00cc03d8027010a11ec23f801d0aa202a4230401d8066000c01080051566142c28b8027006e028c053803500f6000473a8b391db63b941008417003a1b5c36a8d030c2e1d24417819f069202644138e9e806b00cc0018005156600d403d8027000200dc8dc80a51b2d00d60138035010500de0418026806b087c0198027010a000405280a7143e0a546e040218042011c0134033800601e2016c0d104e900860028001175e00840008dff010a000c0008df922c200b2010c00500022ebc00080211bfe000401f8033232a43a46fd8a371bbe00b46c68deb056611b45d4855107f6331428b902b15ee250400e8d6c8067000c0008df8805b000c00280011bf22acc700402180020dc46ff400b81fe0332001c00300023b7c013800b0076472401b8185010a1384000846d0122016c5d485510b6a20bc8928461004224ec3c880b900b200cc024802d086e267c50891490af214447f6403380d62c42016c02708da008404280910aa21184270800b105e24ec02c8037030a47245d4804f000200b40298a5514ae290c38c80d8805b009c2368021010a02442a8846109c2002c417893b00b200dc8e48ba9009e00047318e2d1d1e025c06c4021804e02445d48037030a002c02d802280170014000800b006a3b74013800b007e11b4028804f006e061404284e10002154403a85b506e24494230821701ea44148ab91490892267c039909f015618840d7817d012e0104485400b806e014400180011672012468180ff009e3804013800b1cea080408191d11c7a1af435d80690dfa3c448348d6b007e071c208400b84ca009a001c02704ca00dc0168163027e160c0278185004e00042318fdb0042000c7398b110092426487187e102521b4466c80b306d21ce4373803b105e3a6c5bb8fd31d1a38742ab827d23a6117c36582bb0c6e0cc489c81e901c2) (ReplayFast.packedGroup 5 0x2c00180070e1e02f2003c0070013000c006800a800f02ec004801500f6114c007850b0dfe0c7c00c80170d6a00e418b8519000e021c00f801101120504038809900fe03ec07680bf048e1d0200dc05716c2013a00cc00901b2012c23683b30dfe01ec00ac00f0a1600cc01a80bb1fd600da007c00908da11340ad800f000215442da8015208a13a426784d108ba15e40678093213900562268009001e3c5c23685b50a32367c000850b0a2e019400b8011002a110c8ab8ff909d6013419f802b21ea0bac067400f8032003c2268bd90a6a01148ab800908da056c02581e08033003c022915709321134285800908da005c221880d1ff203dc28c80250032247c328807b0866017c3c74019801211b422680170886142c02291571ff21464275833f010e007c28b806509060054015893505de0bac0ee80770076036c05d80370272006a00ac0870a160304075808100d203e4080801a801f1134285800908da003c8828014801f003c22280190a8a00446c5400f801e01542188ff91f121514220401982b6110c222876d0a8a078200ac0090df6142c226851700ca11b4216842f0fe2003c0088443088a12cc2a2833f211a2f2c28c8015126a02c42828078802b0024226850b0a2e019421687f108da10bc0078443088a1514846801109660cfc5e58519066a3e147b585bb002a194400e868500320f5417583d2803b0a6c20f88130729002603e80f10052142c010823300f614640208d9f0046186c05d8009003900a628c803a8043008403d807d0a32142c270802d005200d2010c0330a161bfc18f80bb006a01f4270802d0a1600dc25585190076053403e84e1004202b443240218042252424188648057094c40e8bca804700d4011807b000a00a6019803716c200ea011c2bf000a11a422682f102b60f0c29b85311b1e20ec3778ff922ae00442b74005800a142c0014005800a01f40688001004d0066318838e8017118c0134009840203fc0148259029a006436686c90e06104c36f80610016002424a81c30a5e457a00dc1650085004e2328002801b0004002c46501790006000846d010a1544230800d09b640ac2da8005018a01bc01f800108da02142a88461001a136c26e85b5224a006c8a49157133e4272006c00d000200140628074801b3e6400085b500360014062800d0026411c1b8852f2066008c06380dd00d6034c06480ff1f35008e0c2817d018a008c0a78313121e00ac89e85468057061408b4023830a05f472f80cd01be3a9c10080ff027205941db882b05962462009c00d030a05f47cc80010b6a154400d8005018a3ce42bd8ff10512004c08b80230056)) (q (ReplayFast.packedGroup 2 0x4a006c00d000e1284001865d1299002e0058003000202f400d80508027003c210869280230024285846d00061544003809d0f7614c4892800d107611840058437176a2a4425090b923c1003e0058069010203e406087531d550036003830f06123f92005c003000202f400380331c0e004a001c02708ce) (ReplayFast.packedGroup 1 0xe0024000847d0975000600480110006000405e80070ee212ec82a807b000a112428c851708fe008c01e8e0d0016003400784211182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27002 : (runProg 6 (evenMask 217) (s27002,get4 s27002 0) p27002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h78 h98 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2011 104)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4354,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,(R Z6166 u71 71),Z1001,Z1001⟩,⟨Z1626,Z7022,Z1626,Z1626⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7550 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z192,(R Z4795 u8 8),Z192,Z192⟩,⟨Z1133,Z6664,Z1133,Z1133⟩,⟨(R u104 Z2056 104),(R (R Z7152 u71 71) u108 108),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨Z3262,(R (R Z7678 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z578,Z4976,Z578,Z578⟩,⟨Z1253,Z6807,Z1253,Z1253⟩,⟨(R u112 Z2415 112),(R Z7275 u108 108),(R u112 Z2415 112),(R u112 Z2415 112)⟩,Z3493⟩,⟨⟨(R Z775 u71 71),Z5461,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1487,Z6916,Z1487,Z1487⟩,⟨(R Z2805 u102 102),(R (R Z7394 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z6323 u108 108),Z1044,Z1044⟩,⟨Z1656,(R (R Z7046 u71 71) u108 108),Z1656,Z1656⟩,⟨(R u57 Z3112 57),(R (R Z7574 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z391,(R Z4838 u8 8),Z391,Z391⟩,⟨Z1151,Z6719,Z1151,Z1151⟩,⟨(R u98 Z2161 98),Z7177,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u112 Z3296 112),(R Z7717 u108 108),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z618,(R Z5088 u78 78),Z618,Z618⟩,⟨Z1352,Z6833,Z1352,Z1352⟩,⟨(R u121 Z2516 121),Z7292,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3566⟩,⟨⟨(R u112 Z813 112),Z5752,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1510,Z6941,Z1510,Z1510⟩,⟨Z2857,(R Z7427 u108 108),Z2857,Z2857⟩,(R Z4034 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4734 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R Z6421 u108 108),Z1095,Z1095⟩,⟨(R Z1812 u97 97),(R Z7070 u71 71),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z3178,Z7618,Z3178,Z3178⟩⟩,⟨⟨(R u65 Z450 65),(R Z4901 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,(R (R (R Z6744 u52 52) u71 71) u116 116),Z1206,Z1206⟩,⟨Z2232,Z7200,Z2232,Z2232⟩,⟨Z3355,Z7789,Z3355,Z3355⟩⟩,⟨⟨Z676,(R Z5144 u78 78),Z676,Z676⟩,⟨(R u91 Z1389 91),Z6871,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2594,Z7332,Z2594,Z2594⟩,Z3647⟩,⟨⟨Z904,Z6008,Z904,Z904⟩,⟨Z1531,(R Z6964 u108 108),Z1531,Z1531⟩,⟨(R u104 Z2901 104),(R Z7472 u108 108),(R u104 Z2901 104),(R u104 Z2901 104)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4758 u8 8) u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,Z6580,Z1111,Z1111⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z7101 u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z3206,Z7640,Z3206,Z3206⟩⟩,⟨⟨Z509,Z4922,Z509,Z509⟩,⟨Z1236,Z6774,Z1236,Z1236⟩,⟨Z2329,Z7236,Z2329,Z2329⟩,⟨Z3417,(R Z7830 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨(R u91 Z1427 91),(R (R Z6894 u71 71) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2746 101),Z7368,(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3823⟩,⟨⟨Z932,Z6082,Z932,Z932⟩,⟨(R u27 Z1560 27),(R (R Z6988 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2943 121),Z7506,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4406,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1021,(R Z6206 u108 108),Z1021,Z1021⟩,⟨Z1630,Z7026,Z1630,Z1630⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7554,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z4803 u8 8),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1137,(R (R Z6674 u52 52) u116 116),Z1137,Z1137⟩,⟨(R u121 Z2096 121),(R (R Z7156 u71 71) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3266,(R (R Z7682 u52 52) u116 116),Z3266,Z3266⟩⟩,⟨⟨Z592,Z5032,Z592,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6813,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2434,(R (R Z7279 u52 52) u116 116),Z2434,Z2434⟩,Z3515⟩,⟨⟨Z780,Z5562,Z780,Z780⟩,⟨Z1495,Z6921,Z1495,Z1495⟩,⟨Z2815,Z7398,Z2815,Z2815⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z6336 u52 52) u116 116),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u98 Z1753 98),(R Z7051 u71 71),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u121 Z3138 121),Z7585,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z396,(R Z4856 u8 8),Z396,Z396⟩,⟨Z1175,Z6726,Z1175,Z1175⟩,⟨Z2170,(R (R Z7184 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u112 Z3304 112),(R (R Z7727 u52 52) u116 116),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z5115 u78 78),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1357,Z6851,Z1357,Z1357⟩,⟨(R u121 Z2529 121),Z7301,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3591⟩,⟨⟨(R u112 Z823 112),Z5870,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨Z1516,Z6947,Z1516,Z1516⟩,⟨Z2863,Z7432,Z2863,Z2863⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4740 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,(R (R Z6434 u52 52) u116 116),Z1099,Z1099⟩,⟨Z1818,(R Z7077 u71 71),Z1818,Z1818⟩,⟨Z3186,(R (R Z7623 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z471,(R Z4905 u78 78),Z471,Z471⟩,⟨Z1214,Z6753,Z1214,Z1214⟩,⟨Z2243,Z7212,Z2243,Z2243⟩,⟨Z3375,Z7794,Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z5168 u78 78),Z680,Z680⟩,⟨(R u91 Z1393 91),Z6875,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2641 u116 116),(R (R Z7339 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3743⟩,⟨⟨Z911,Z6024,Z911,Z911⟩,⟨Z1539,Z6969,Z1539,Z1539⟩,⟨(R u121 Z2931 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4766 u8 8) u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1115,Z6596,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7112 u71 71),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z3210,(R (R Z7656 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z541 91),Z4928,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1240,Z6782,Z1240,Z1240⟩,⟨(R u112 Z2358 112),(R (R Z7244 u52 52) u116 116),(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3445,Z7834,Z3445,Z3445⟩⟩,⟨⟨Z733,Z5352,Z733,Z733⟩,⟨Z1447,Z6901,Z1447,Z1447⟩,⟨(R Z2775 u53 53),(R Z7380 u108 108),(R Z2775 u53 53),(R Z2775 u53 53)⟩,Z3830⟩,⟨⟨(R u27 Z941 27),Z6090,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),Z7003,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2948 57),Z7513,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z6234,Z1032,Z1032⟩,⟨Z1643,(R (R Z7031 u52 52) u116 116),Z1643,Z1643⟩,⟨(R Z3076 u52 52),Z7559,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4814 u8 8),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1141,Z6686,Z1141,Z1141⟩,⟨(R u121 Z2109 121),(R Z7161 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3273,Z7699,Z3273,Z3273⟩⟩,⟨⟨Z603,(R Z5062 u78 78),Z603,Z603⟩,⟨Z1307,(R Z6822 u108 108),Z1307,Z1307⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R Z7283 u52 52) u116 116),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,Z3522⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z5661,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1500,Z6927,Z1500,Z1500⟩,⟨Z2836,(R (R Z7407 u52 52) u116 116),Z2836,Z2836⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,Z6358,Z1072,Z1072⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z7057 u71 71),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u121 Z3149 121),(R (R Z7601 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z400 u71 71),(R Z4863 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1187,Z6730,Z1187,Z1187⟩,⟨(R Z2217 u108 108),Z7190,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u112 Z3310 112),(R Z7779 u108 108),(R u112 Z3310 112),(R u112 Z3310 112)⟩⟩,⟨⟨(R Z666 u78 78),(R Z5122 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1379 91),(R Z6863 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u98 Z2573 98),(R (R Z7316 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3613⟩,⟨⟨(R u65 Z859 65),Z5964,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1520,Z6953,Z1520,Z1520⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7440 u52 52) u116 116),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4745 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1103,(R Z6468 u108 108),Z1103,Z1103⟩,⟨(R u104 Z1851 104),(R Z7082 u71 71),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3195,(R (R Z7628 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z484,(R Z4911 u78 78),Z484,Z484⟩,⟨(R Z1224 u8 8),Z6759,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2310 101),Z7224,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3384,(R Z7820 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z684,(R Z5192 u78 78),Z684,Z684⟩,⟨(R u27 Z1401 27),(R (R Z6880 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2729 101),Z7347,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3750⟩,⟨⟨Z920,Z6050,Z920,Z920⟩,⟨Z1548,Z6976,Z1548,Z1548⟩,⟨(R u121 Z2935 121),(R Z7494 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z181,(R Z4774 u8 8),Z181,Z181⟩,⟨Z1125,(R (R (R Z6640 u52 52) u108 108) u116 116),Z1125,Z1125⟩,⟨(R u101 Z1996 101),(R Z7117 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3237,(R (R (R Z7669 u52 52) u108 108) u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z550 91),Z4953,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1245,Z6790,Z1245,Z1245⟩,⟨(R (R (R Z2403 u39 39) u45 45) u48 48),Z7260,(R (R (R Z2403 u39 39) u45 45) u48 48),(R (R (R Z2403 u39 39) u45 45) u48 48)⟩,⟨Z3469,(R (R Z7839 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z753,Z5431,Z753,Z753⟩,⟨Z1469,Z6906,Z1469,Z1469⟩,⟨Z2786,(R (R Z7384 u52 52) u116 116),Z2786,Z2786⟩,Z3860⟩,⟨⟨(R u91 Z970 91),(R (R Z6142 u71 71) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1592 91),Z7007,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2976 121),Z7520,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u116 116),Z6300,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1649,Z7035,Z1649,Z1649⟩,⟨(R (R Z3102 u108 108) u116 116),Z7566,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4821 u8 8),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1145,(R (R Z6698 u52 52) u116 116),Z1145,Z1145⟩,⟨(R u98 Z2148 98),(R (R (R Z7167 u52 52) u71 71) u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z3282,(R Z7713 u108 108),Z3282,Z3282⟩⟩,⟨⟨(R Z614 u108 108),(R Z5069 u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1345,Z6826,Z1345,Z1345⟩,⟨(R u112 (R u104 Z2476 104) 112),(R (R Z7287 u52 52) u116 116),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,Z3546⟩,⟨⟨Z808,Z5748,Z808,Z808⟩,⟨Z1505,Z6934,Z1505,Z1505⟩,⟨Z2853,Z7417,Z2853,Z2853⟩,(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4722,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1091,(R (R Z6386 u52 52) u116 116),Z1091,Z1091⟩,⟨Z1773,(R Z7065 u71 71),Z1773,Z1773⟩,⟨Z3170,(R (R (R Z7614 u52 52) u108 108) u116 116),Z3170,Z3170⟩⟩,⟨⟨(R u65 Z434 65),(R Z4879 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1198 u71 71),(R Z6734 u71 71),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2222,Z7196,Z2222,Z2222⟩,⟨Z3341,Z7784,Z3341,Z3341⟩⟩,⟨⟨Z672,(R Z5127 u78 78),Z672,Z672⟩,⟨(R u91 Z1384 91),(R Z6867 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2585,(R Z7325 u108 108),Z2585,Z2585⟩,Z3619⟩,⟨⟨(R u65 Z875 65),Z5996,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1526,Z6957,Z1526,Z1526⟩,⟨(R u104 Z2893 104),(R Z7468 u108 108),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z4114⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4751 u8 8) u78 78),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1107,(R Z6507 u108 108),Z1107,Z1107⟩,⟨(R u101 Z1897 101),(R Z7090 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z3202,(R Z7636 u108 108),Z3202,Z3202⟩⟩,⟨⟨Z501,(R Z4917 u78 78),Z501,Z501⟩,⟨Z1231,Z6764,Z1231,Z1231⟩,⟨(R u101 Z2317 101),(R Z7231 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3390,(R Z7824 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z688,Z5204,Z688,Z688⟩,⟨(R u91 Z1423 91),(R Z6885 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2738 101),Z7364,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3756⟩,⟨⟨Z927,Z6060,Z927,Z927⟩,⟨(R Z1552 u78 78),Z6981,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u121 Z2939 121),Z7498,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z188,(R Z4781 u8 8),Z188,Z188⟩,⟨Z1129,(R Z6651 u108 108),Z1129,Z1129⟩,⟨(R u112 (R u104 Z2045 104) 112),(R Z7126 u71 71),(R u112 (R u104 Z2045 104) 112),(R u112 (R u104 Z2045 104) 112)⟩,⟨Z3251,(R (R Z7674 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z558 91),Z4965,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1249,Z6800,Z1249,Z1249⟩,⟨(R u112 Z2409 112),Z7264,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3475,Z7846,Z3475,Z3475⟩⟩,⟨⟨Z766,Z5452,Z766,Z766⟩,⟨Z1477,Z6912,Z1477,Z1477⟩,⟨(R Z2800 u102 102),Z7389,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3874⟩,⟨⟨(R u91 Z979 91),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,(R (R (R Z7018 u52 52) u108 108) u116 116),Z1606,Z1606⟩,⟨(R u121 Z2980 121),(R Z7546 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4358,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u52 52),Z6188,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1627,(R (R Z7023 u52 52) u116 116),Z1627,Z1627⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7551 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z193,(R Z4799 u8 8),Z193,Z193⟩,⟨Z1134,Z6666,Z1134,Z1134⟩,⟨(R u112 (R u104 Z2057 104) 112),(R (R Z7153 u71 71) u108 108),(R u112 (R u104 Z2057 104) 112),(R u112 (R u104 Z2057 104) 112)⟩,⟨Z3263,Z7679,Z3263,Z3263⟩⟩,⟨⟨Z580,Z5017,Z580,Z580⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6809,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 Z2416 112),(R Z7276 u108 108),(R u112 Z2416 112),(R u112 Z2416 112)⟩,Z3495⟩,⟨⟨(R Z776 u71 71),Z5462,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1489,Z6917,Z1489,Z1489⟩,⟨Z2806,Z7395,Z2806,Z2806⟩,Z3882⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4558,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1053,Z6326,Z1053,Z1053⟩,⟨Z1657,(R Z7047 u71 71),Z1657,Z1657⟩,⟨(R u121 Z3132 121),Z7575,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4849 u8 8),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1152,Z6720,Z1152,Z1152⟩,⟨Z2162,(R Z7181 u108 108),Z2162,Z2162⟩,⟨(R u112 Z3298 112),(R (R Z7719 u52 52) u116 116),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z621,(R Z5091 u78 78),Z621,Z621⟩,⟨Z1354,(R (R Z6835 u52 52) u116 116),Z1354,Z1354⟩,⟨(R u121 Z2519 121),Z7295,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3572⟩,⟨⟨Z820,Z5834,Z820,Z820⟩,⟨Z1511,(R (R Z6942 u52 52) u116 116),Z1511,Z1511⟩,⟨Z2858,Z7428,Z2858,Z2858⟩,(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4736 u8 8),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1096,(R Z6422 u108 108),Z1096,Z1096⟩,⟨(R Z1813 u97 97),(R Z7071 u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z3180,(R (R Z7619 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z455,(R Z4902 u8 8),Z455,Z455⟩,⟨Z1208,(R Z6746 u71 71),Z1208,Z1208⟩,⟨Z2233,Z7206,Z2233,Z2233⟩,⟨Z3357,(R (R Z7791 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z677,(R Z5145 u78 78),Z677,Z677⟩,⟨(R u91 Z1390 91),Z6872,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2620,(R Z7336 u108 108),Z2620,Z2620⟩,Z3651⟩,⟨⟨Z906,(R (R Z6014 u52 52) u116 116),Z906,Z906⟩,⟨Z1533,Z6965,Z1533,Z1533⟩,⟨(R u104 Z2905 104),(R Z7473 u108 108),(R u104 Z2905 104),(R u104 Z2905 104)⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4759 u8 8) u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1112,Z6582,Z1112,Z1112⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R (R Z7103 u52 52) u71 71) u116 116),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z3207,(R Z7653 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R Z510 u78 78),Z4923,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1237,(R (R Z6775 u52 52) u116 116),Z1237,Z1237⟩,⟨Z2348,Z7239,Z2348,Z2348⟩,⟨Z3432,(R Z7831 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z726,Z5288,Z726,Z726⟩,⟨(R u91 Z1428 91),(R (R (R Z6897 u52 52) u71 71) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2748,(R Z7377 u108 108),Z2748,Z2748⟩,Z3824⟩,⟨⟨Z933,Z6084,Z933,Z933⟩,⟨(R u27 Z1565 27),Z6989,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2944 121),Z7507,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,(R (R Z6218 u52 52) u116 116),Z1026,Z1026⟩,⟨Z1631,(R (R Z7027 u52 52) u116 116),Z1631,Z1631⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7555,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z247,(R Z4805 u8 8),Z247,Z247⟩,⟨Z1138,(R (R Z6676 u52 52) u116 116),Z1138,Z1138⟩,⟨(R u121 Z2100 121),(R (R Z7157 u71 71) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3268,(R (R Z7683 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z593,(R Z5057 u78 78),Z593,Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6814 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 (R u104 Z2463 104) 112),Z7280,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,Z3517⟩,⟨⟨Z783,Z5587,Z783,Z783⟩,⟨Z1496,Z6923,Z1496,Z1496⟩,⟨Z2824,Z7400,Z2824,Z2824⟩,(R (R Z3978 u8 8) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z6340,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u98 Z1754 98),(R Z7052 u71 71),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u121 Z3142 121),Z7586,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4857 u8 8),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1176,(R (R Z6727 u52 52) u116 116),Z1176,Z1176⟩,⟨Z2175,Z7185,Z2175,Z2175⟩,⟨(R u112 Z3306 112),(R (R Z7729 u52 52) u116 116),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z5116 u78 78),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1358,(R (R Z6852 u52 52) u116 116),Z1358,Z1358⟩,⟨(R u121 Z2532 121),(R (R Z7303 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3593⟩,⟨⟨(R Z824 u78 78),Z5871,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1517,Z6948,Z1517,Z1517⟩,⟨Z2868,Z7433,Z2868,Z2868⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4741 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1100,Z6438,Z1100,Z1100⟩,⟨Z1827,(R (R (R Z7078 u52 52) u71 71) u116 116),Z1827,Z1827⟩,⟨Z3192,Z7624,Z3192,Z3192⟩⟩,⟨⟨Z480,(R Z4907 u78 78),Z480,Z480⟩,⟨Z1216,Z6755,Z1216,Z1216⟩,⟨(R Z2245 u48 48),Z7213,(R Z2245 u48 48),(R Z2245 u48 48)⟩,⟨Z3376,Z7795,Z3376,Z3376⟩⟩,⟨⟨Z681,(R Z5188 u78 78),Z681,Z681⟩,⟨Z1394,Z6876,Z1394,Z1394⟩,⟨(R Z2642 u116 116),Z7340,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3745⟩,⟨⟨Z913,Z6044,Z913,Z913⟩,⟨Z1541,Z6971,Z1541,Z1541⟩,⟨(R u121 Z2932 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4769 u8 8),Z172,Z172⟩,⟨Z1122,(R Z6634 u108 108),Z1122,Z1122⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z7113 u71 71),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z3211,Z7657,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z544 91),Z4933,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1241,Z6787,Z1241,Z1241⟩,⟨(R u112 Z2367 112),Z7245,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3446,Z7835,Z3446,Z3446⟩⟩,⟨⟨Z738,Z5420,Z738,Z738⟩,⟨Z1450,Z6902,Z1450,Z1450⟩,⟨Z2780,(R Z7381 u108 108),Z2780,Z2780⟩,Z3832⟩,⟨⟨(R u27 Z947 27),Z6096,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1586 91),Z7004,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2973 121),(R Z7515 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4502,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z6272,Z1036,Z1036⟩,⟨Z1644,(R (R Z7032 u52 52) u116 116),Z1644,Z1644⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7561 u52 52) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4815 u8 8),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1142,(R (R Z6690 u52 52) u116 116),Z1142,Z1142⟩,⟨(R Z2112 u97 97),(R (R (R Z7163 u52 52) u71 71) u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z3275,(R (R Z7701 u52 52) u116 116),Z3275,Z3275⟩⟩,⟨⟨Z605,(R Z5063 u78 78),Z605,Z605⟩,⟨Z1324,Z6823,Z1324,Z1324⟩,⟨(R u112 (R u104 Z2470 104) 112),Z7284,(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,Z3524⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z5716,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1501,(R (R Z6928 u52 52) u116 116),Z1501,Z1501⟩,⟨Z2841,Z7411,Z2841,Z2841⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1073,(R Z6374 u108 108),Z1073,Z1073⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7061 u71 71) u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u121 Z3150 121),Z7602,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z406,(R Z4864 u8 8),Z406,Z406⟩,⟨Z1189,(R Z6731 u71 71),Z1189,Z1189⟩,⟨(R Z2219 u108 108),Z7191,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3312,(R Z7780 u108 108),Z3312,Z3312⟩⟩,⟨⟨(R Z668 u78 78),(R Z5123 u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1380 91),(R Z6864 u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2574,Z7318,Z2574,Z2574⟩,Z3614⟩,⟨⟨(R u65 Z862 65),Z5966,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1521,Z6954,Z1521,Z1521⟩,⟨Z2887,Z7441,Z2887,Z2887⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4747 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1104,Z6476,Z1104,Z1104⟩,⟨(R u104 (R u98 Z1857 98) 104),(R Z7083 u71 71),(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨Z3198,(R (R Z7629 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z485,(R Z4912 u78 78),Z485,Z485⟩,⟨(R Z1225 u8 8),(R (R Z6760 u52 52) u116 116),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2311 101),Z7225,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3385,(R Z7821 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z685,Z5194,Z685,Z685⟩,⟨(R u27 Z1402 27),Z6881,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2732 101),(R (R Z7349 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3752⟩,⟨⟨Z922,Z6054,Z922,Z922⟩,⟨(R Z1549 u78 78),Z6977,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u121 Z2936 121),Z7495,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨Z184,(R Z4775 u8 8),Z184,Z184⟩,⟨Z1126,(R Z6642 u108 108),Z1126,Z1126⟩,⟨(R u101 Z1998 101),(R (R Z7121 u71 71) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z3239,(R Z7670 u108 108),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z554 91),Z4955,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1246,Z6793,Z1246,Z1246⟩,⟨(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R Z7261 u52 52) u116 116),(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R (R Z2404 u39 39) u45 45) u48 48)⟩,⟨Z3470,Z7840,Z3470,Z3470⟩⟩,⟨⟨Z754,Z5432,Z754,Z754⟩,⟨Z1470,Z6908,Z1470,Z1470⟩,⟨Z2790,Z7385,Z2790,Z2790⟩,Z3861⟩,⟨⟨(R u91 Z971 91),(R (R Z6144 u71 71) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),Z7008,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2977 121),Z7533,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4538,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u116 116),Z6308,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1653,Z7036,Z1653,Z1653⟩,⟨(R (R Z3103 u108 108) u116 116),Z7567,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4822 u8 8),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1146,Z6714,Z1146,Z1146⟩,⟨Z2150,(R (R (R Z7168 u52 52) u71 71) u116 116),Z2150,Z2150⟩,⟨Z3292,(R (R (R Z7714 u52 52) u108 108) u116 116),Z3292,Z3292⟩⟩,⟨⟨(R Z615 u108 108),(R Z5074 u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1347,Z6827,Z1347,Z1347⟩,⟨(R u112 Z2477 112),(R (R Z7288 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3547⟩,⟨⟨Z809,Z5749,Z809,Z809⟩,⟨Z1506,Z6935,Z1506,Z1506⟩,⟨Z2854,(R (R Z7419 u52 52) u116 116),Z2854,Z2854⟩,(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1092,(R (R Z6388 u52 52) u116 116),Z1092,Z1092⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7067 u71 71),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z3172,(R Z7615 u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u65 Z437 65),(R Z4898 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1199 u71 71),(R Z6737 u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2225,Z7197,Z2225,Z2225⟩,⟨Z3351,Z7785,Z3351,Z3351⟩⟩,⟨⟨Z673,(R Z5136 u78 78),Z673,Z673⟩,⟨(R u91 Z1385 91),(R Z6868 u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u98 Z2586 98),Z7327,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3620⟩,⟨⟨Z878,(R Z6002 u108 108),Z878,Z878⟩,⟨Z1527,Z6959,Z1527,Z1527⟩,⟨(R u104 Z2895 104),(R Z7469 u108 108),(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z4118⟩⟩,⟨⟨⟨Z141,(R (R Z4753 u8 8) u78 78),Z141,Z141⟩,⟨Z1108,Z6510,Z1108,Z1108⟩,⟨(R u101 Z1901 101),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3203,Z7637,Z3203,Z3203⟩⟩,⟨⟨(R Z506 u78 78),(R Z4918 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1232,Z6768,Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z7232,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3412,(R Z7825 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z689,Z5214,Z689,Z689⟩,⟨(R u91 Z1424 91),(R Z6886 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2740 101),Z7365,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3757⟩,⟨⟨Z929,Z6066,Z929,Z929⟩,⟨(R u27 Z1554 27),Z6983,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2940 121),Z7499,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4194⟩⟩,⟨⟨⟨Z189,(R Z4784 u8 8),Z189,Z189⟩,⟨Z1130,(R (R Z6658 u52 52) u116 116),Z1130,Z1130⟩,⟨(R u112 (R u104 Z2046 104) 112),(R Z7140 u71 71),(R u112 (R u104 Z2046 104) 112),(R u112 (R u104 Z2046 104) 112)⟩,⟨Z3258,Z7675,Z3258,Z3258⟩⟩,⟨⟨Z560,Z4968,Z560,Z560⟩,⟨Z1250,(R (R Z6802 u52 52) u116 116),Z1250,Z1250⟩,⟨(R u112 Z2411 112),(R Z7272 u108 108),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3488,(R (R Z7849 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z771 u71 71),Z5454,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1481,(R (R Z6913 u52 52) u116 116),Z1481,Z1481⟩,⟨(R Z2802 u102 102),Z7390,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3875⟩,⟨⟨(R u91 Z980 91),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1620,(R Z7019 u108 108),Z1620,Z1620⟩,⟨(R u121 Z2981 121),(R Z7547 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4366,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1016,Z6190,Z1016,Z1016⟩,⟨Z1628,Z7024,Z1628,Z1628⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7552,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4800 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1135,Z6668,Z1135,Z1135⟩,⟨(R u104 (R Z2060 u102 102) 104),(R (R (R (R Z7154 u52 52) u71 71) u108 108) u116 116),(R u104 (R Z2060 u102 102) 104),(R u104 (R Z2060 u102 102) 104)⟩,⟨Z3264,Z7680,Z3264,Z3264⟩⟩,⟨⟨Z583,Z5019,Z583,Z583⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6811 u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 Z2417 112),(R Z7277 u108 108),(R u112 Z2417 112),(R u112 Z2417 112)⟩,Z3510⟩,⟨⟨Z777,Z5510,Z777,Z777⟩,⟨Z1493,Z6918,Z1493,Z1493⟩,⟨Z2811,Z7396,Z2811,Z2811⟩,Z3883⟩⟩,⟨⟨⟨Z35,Z4574,Z35,Z35⟩,⟨(R Z1063 u5 5),Z6328,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1658,(R Z7048 u71 71),Z1658,Z1658⟩,⟨(R u121 Z3136 121),(R Z7581 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4851 u8 8),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1158,Z6722,Z1158,Z1158⟩,⟨(R u98 Z2163 98),Z7182,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u112 Z3300 112),Z7721,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R Z639 u5 5),(R Z5104 u78 78),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1355,Z6837,Z1355,Z1355⟩,⟨(R u121 Z2523 121),Z7296,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3575⟩,⟨⟨(R u112 Z821 112),Z5836,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1513,Z6943,Z1513,Z1513⟩,⟨Z2859,Z7429,Z2859,Z2859⟩,(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4737 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1097,(R Z6423 u108 108),Z1097,Z1097⟩,⟨(R Z1814 u97 97),(R (R Z7075 u71 71) u108 108),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z3181,Z7620,Z3181,Z3181⟩⟩,⟨⟨Z459,(R Z4903 u8 8),Z459,Z459⟩,⟨Z1210,Z6748,Z1210,Z1210⟩,⟨Z2237,(R Z7208 u108 108),Z2237,Z2237⟩,⟨Z3372,(R (R Z7792 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z678,(R Z5146 u78 78),Z678,Z678⟩,⟨(R u91 Z1391 91),Z6873,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2632,Z7337,Z2632,Z2632⟩,Z3725⟩,⟨⟨Z908,(R (R Z6016 u52 52) u116 116),Z908,Z908⟩,⟨Z1535,(R (R Z6967 u52 52) u116 116),Z1535,Z1535⟩,⟨(R Z2907 u116 116),(R (R Z7475 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4760 u8 8) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1113,Z6584,Z1113,Z1113⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z7107 u71 71),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z3208,Z7654,Z3208,Z3208⟩⟩,⟨⟨(R Z511 u78 78),Z4926,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1238,Z6776,Z1238,Z1238⟩,⟨(R (R Z2352 u45 45) u48 48),(R Z7241 u108 108),(R (R Z2352 u45 45) u48 48),(R (R Z2352 u45 45) u48 48)⟩,⟨Z3441,(R Z7832 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z728,Z5291,Z728,Z728⟩,⟨(R u91 Z1429 91),(R Z6898 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2753,(R Z7378 u108 108),Z2753,Z2753⟩,Z3825⟩,⟨⟨Z934,(R (R Z6086 u52 52) u116 116),Z934,Z934⟩,⟨(R u91 Z1580 91),Z6990,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2945 121),(R (R Z7508 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4414,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1027,Z6222,Z1027,Z1027⟩,⟨Z1632,Z7028,Z1632,Z1632⟩,⟨(R Z3074 u52 52),(R (R Z7557 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R Z4811 u8 8),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1139,Z6680,Z1139,Z1139⟩,⟨(R u121 Z2102 121),(R Z7158 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3269,(R (R Z7684 u52 52) u116 116),Z3269,Z3269⟩⟩,⟨⟨Z596,(R Z5059 u78 78),Z596,Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6815,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 Z2464 112),Z7281,(R u112 Z2464 112),(R u112 Z2464 112)⟩,Z3519⟩,⟨⟨Z789,Z5596,Z789,Z789⟩,⟨Z1498,(R Z6925 u108 108),Z1498,Z1498⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7404 u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4634,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z6346,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7054 u71 71),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u121 Z3143 121),(R Z7598 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4858 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1178,Z6728,Z1178,Z1178⟩,⟨Z2207,Z7186,Z2207,Z2207⟩,⟨(R u112 Z3307 112),(R Z7776 u108 108),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z5117 u78 78),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1377 27),Z6853,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2537 u97 97),Z7304,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3602⟩,⟨⟨(R u1 Z836 1),Z5872,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1518,Z6950,Z1518,Z1518⟩,⟨Z2874,(R Z7437 u108 108),Z2874,Z2874⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4742 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,Z6444,Z1101,Z1101⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z7080 u71 71),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z3193,Z7625,Z3193,Z3193⟩⟩,⟨⟨Z481,(R Z4908 u78 78),Z481,Z481⟩,⟨Z1219,(R Z6757 u108 108),Z1219,Z1219⟩,⟨(R u101 Z2304 101),(R Z7220 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3378,(R Z7818 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z682,(R Z5189 u78 78),Z682,Z682⟩,⟨(R u27 Z1395 27),(R (R Z6878 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2644 u116 116),Z7342,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3747⟩,⟨⟨Z914,Z6046,Z914,Z914⟩,⟨Z1544,Z6973,Z1544,Z1544⟩,⟨(R u121 Z2933 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z173,(R Z4770 u8 8),Z173,Z173⟩,⟨Z1123,(R Z6635 u108 108),Z1123,Z1123⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z3219,(R Z7667 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z546 91),Z4934,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1243,Z6788,Z1243,Z1243⟩,⟨(R (R Z2380 u78 78) u102 102),Z7246,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3447,(R (R Z7837 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z739,Z5421,Z739,Z739⟩,⟨Z1455,Z6903,Z1455,Z1455⟩,⟨Z2783,(R Z7382 u108 108),Z2783,Z2783⟩,Z3854⟩,⟨⟨(R u91 Z964 91),(R Z6110 u71 71),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1590 91),(R (R Z7005 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2974 121),(R (R Z7518 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u116 116),Z6276,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1646,(R (R Z7033 u52 52) u116 116),Z1646,Z1646⟩,⟨(R Z3100 u116 116),(R (R Z7562 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4816 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1143,(R (R Z6694 u52 52) u116 116),Z1143,Z1143⟩,⟨Z2117,(R Z7165 u71 71),Z2117,Z2117⟩,⟨Z3277,Z7703,Z3277,Z3277⟩⟩,⟨⟨Z608,(R Z5065 u78 78),Z608,Z608⟩,⟨Z1330,Z6824,Z1330,Z1330⟩,⟨(R u112 Z2471 112),Z7285,(R u112 Z2471 112),(R u112 Z2471 112)⟩,Z3525⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z5731,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1502,Z6930,Z1502,Z1502⟩,⟨Z2843,Z7412,Z2843,Z2843⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4714,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1086,(R Z6375 u108 108),Z1086,Z1086⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z7062 u71 71),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z3155,(R Z7612 u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u1 Z411 1),(R Z4865 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u71 71),(R Z6732 u71 71),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R Z2220 u108 108),Z7193,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3321,Z7782,Z3321,Z3321⟩⟩,⟨⟨(R Z669 u78 78),(R Z5124 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1381 91),(R (R (R Z6865 u52 52) u108 108) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2577 98),Z7320,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3615⟩,⟨⟨(R u65 Z866 65),Z5968,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1524,(R (R Z6955 u52 52) u116 116),Z1524,Z1524⟩,⟨(R u104 Z2888 104),(R (R Z7457 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4748 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1105,(R (R Z6478 u52 52) u116 116),Z1105,Z1105⟩,⟨(R u101 Z1895 101),(R Z7084 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z3199,Z7631,Z3199,Z3199⟩⟩,⟨⟨Z495,(R Z4913 u78 78),Z495,Z495⟩,⟨(R Z1227 u8 8),Z6761,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2313 101),Z7227,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3386,(R Z7822 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z686,Z5195,Z686,Z686⟩,⟨(R u91 Z1421 91),Z6882,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2734 101),Z7351,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3753⟩,⟨⟨Z924,Z6056,Z924,Z924⟩,⟨(R Z1550 u78 78),(R (R Z6978 u52 52) u116 116),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u121 Z2937 121),Z7496,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z185,(R Z4776 u8 8),Z185,Z185⟩,⟨Z1127,(R Z6644 u108 108),Z1127,Z1127⟩,⟨(R u112 (R u104 Z2042 104) 112),(R Z7122 u71 71),(R u112 (R u104 Z2042 104) 112),(R u112 (R u104 Z2042 104) 112)⟩,⟨Z3241,(R Z7671 u108 108),Z3241,Z3241⟩⟩,⟨⟨(R u91 Z555 91),Z4963,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1247,Z6795,Z1247,Z1247⟩,⟨(R (R (R Z2406 u39 39) u45 45) u48 48),Z7262,(R (R (R Z2406 u39 39) u45 45) u48 48),(R (R (R Z2406 u39 39) u45 45) u48 48)⟩,⟨Z3471,(R (R Z7843 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z760,Z5441,Z760,Z760⟩,⟨Z1475,(R Z6910 u108 108),Z1475,Z1475⟩,⟨Z2792,Z7386,Z2792,Z2792⟩,Z3866⟩,⟨⟨(R u91 Z973 91),(R Z6150 u71 71),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1597 91),(R Z7016 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2978 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u116 116),(R Z6321 u108 108),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1654,(R Z7037 u71 71),Z1654,Z1654⟩,⟨Z3105,(R Z7571 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z4827 u8 8),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1147,Z6716,Z1147,Z1147⟩,⟨(R u98 Z2152 98),(R (R (R Z7169 u52 52) u71 71) u116 116),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u112 Z3293 112),(R Z7715 u108 108),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z616 u108 108),(R Z5077 u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1350,Z6830,Z1350,Z1350⟩,⟨(R u112 (R u104 Z2481 104) 112),(R (R Z7289 u52 52) u116 116),(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,Z3548⟩,⟨⟨(R u112 Z810 112),Z5750,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1507,(R Z6939 u108 108),Z1507,Z1507⟩,⟨Z2855,Z7422,Z2855,Z2855⟩,(R Z4018 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4730,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1093,Z6390,Z1093,Z1093⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7068 u71 71),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z3173,(R Z7616 u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z441 65),(R Z4899 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1200 u71 71),(R (R Z6741 u71 71) u108 108),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2226,(R (R Z7198 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3352,(R (R Z7787 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z674,(R Z5138 u78 78),Z674,Z674⟩,⟨(R u91 Z1387 91),Z6869,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u98 Z2587 98),(R (R Z7328 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3642⟩,⟨⟨Z883,(R Z6004 u108 108),Z883,Z883⟩,⟨Z1528,Z6960,Z1528,Z1528⟩,⟨(R u104 Z2899 104),(R (R (R Z7470 u52 52) u108 108) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z149,(R (R Z4755 u8 8) u78 78),Z149,Z149⟩,⟨Z1109,Z6512,Z1109,Z1109⟩,⟨(R u101 Z1902 101),(R Z7093 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3204,Z7638,Z3204,Z3204⟩⟩,⟨⟨(R Z507 u78 78),(R Z4920 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1233,(R Z6772 u108 108),Z1233,Z1233⟩,⟨(R u101 Z2322 101),Z7233,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3413,(R (R (R Z7827 u52 52) u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z690,Z5224,Z690,Z690⟩,⟨(R u91 Z1425 91),(R Z6889 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2742 101),(R (R Z7366 u52 52) u116 116),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3789⟩,⟨⟨Z930,Z6068,Z930,Z930⟩,⟨(R u27 Z1558 27),(R Z6985 u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2941 121),Z7503,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4198⟩⟩,⟨⟨⟨Z190,(R Z4785 u8 8),Z190,Z190⟩,⟨Z1131,(R (R Z6660 u52 52) u116 116),Z1131,Z1131⟩,⟨(R u112 (R u104 Z2054 104) 112),(R (R (R Z7141 u52 52) u71 71) u116 116),(R u112 (R u104 Z2054 104) 112),(R u112 (R u104 Z2054 104) 112)⟩,⟨Z3259,Z7676,Z3259,Z3259⟩⟩,⟨⟨Z565,Z4969,Z565,Z565⟩,⟨Z1251,Z6803,Z1251,Z1251⟩,⟨(R u112 Z2412 112),(R Z7273 u108 108),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3489,(R (R Z7850 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z772 u71 71),Z5455,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1482,Z6914,Z1482,Z1482⟩,⟨(R Z2803 u102 102),(R (R Z7392 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3879⟩,⟨⟨(R u91 Z982 91),(R Z6162 u71 71),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,(R Z7020 u108 108),Z1621,Z1621⟩,⟨(R u121 Z2982 121),(R (R (R Z7548 u52 52) u108 108) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z6200,Z1018,Z1018⟩,⟨Z1629,Z7025,Z1629,Z1629⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7553 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4802 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1136,Z6672,Z1136,Z1136⟩,⟨(R u121 Z2093 121),(R (R Z7155 u71 71) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3265,Z7681,Z3265,Z3265⟩⟩,⟨⟨Z590,Z5020,Z590,Z590⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6812,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u112 Z2418 112),Z7278,(R u112 Z2418 112),(R u112 Z2418 112)⟩,Z3512⟩,⟨⟨Z778,Z5521,Z778,Z778⟩,⟨Z1494,Z6920,Z1494,Z1494⟩,⟨Z2813,Z7397,Z2813,Z2813⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z6334 u52 52) u116 116),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u98 Z1752 98),(R (R (R Z7049 u52 52) u71 71) u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z3137 121),(R (R Z7584 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u104 Z395 104),(R Z4855 u8 8),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1164,(R Z6724 u108 108),Z1164,Z1164⟩,⟨(R Z2166 u108 108),Z7183,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u112 Z3302 112),(R (R Z7723 u52 52) u116 116),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z5111 u78 78),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1356,Z6850,Z1356,Z1356⟩,⟨(R u121 Z2525 121),(R Z7300 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3577⟩,⟨⟨(R u112 Z822 112),Z5869,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1515,Z6946,Z1515,Z1515⟩,⟨Z2861,(R (R Z7430 u52 52) u116 116),Z2861,Z2861⟩,(R Z4046 u8 8)⟩⟩,⟨⟨⟨Z88,(R Z4738 u8 8),Z88,Z88⟩,⟨Z1098,Z6428,Z1098,Z1098⟩,⟨(R Z1815 u97 97),(R Z7076 u71 71),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z3184,Z7621,Z3184,Z3184⟩⟩,⟨⟨Z462,(R Z4904 u78 78),Z462,Z462⟩,⟨Z1212,Z6752,Z1212,Z1212⟩,⟨Z2239,(R (R Z7211 u52 52) u116 116),Z2239,Z2239⟩,⟨Z3373,(R (R Z7793 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z5153 u78 78),Z679,Z679⟩,⟨(R u91 Z1392 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2639,Z7338,Z2639,Z2639⟩,Z3742⟩,⟨⟨Z909,Z6022,Z909,Z909⟩,⟨Z1537,Z6968,Z1537,Z1537⟩,⟨(R u121 Z2930 121),Z7476,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4765 u8 8) u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1114,(R (R Z6586 u52 52) u116 116),Z1114,Z1114⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z7111 u71 71) u108 108),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z3209,Z7655,Z3209,Z3209⟩⟩,⟨⟨(R u27 Z518 27),Z4927,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1239,Z6777,Z1239,Z1239⟩,⟨(R u112 Z2356 112),Z7242,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3443,(R (R Z7833 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z732,Z5313,Z732,Z732⟩,⟨(R u91 Z1430 91),(R Z6900 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2764,(R (R (R Z7379 u52 52) u108 108) u116 116),Z2764,Z2764⟩,Z3829⟩,⟨⟨Z935,(R (R Z6088 u52 52) u116 116),Z935,Z935⟩,⟨(R u91 Z1584 91),(R Z7002 u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2947 57),Z7509,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z6230,Z1029,Z1029⟩,⟨Z1640,Z7029,Z1640,Z1640⟩,⟨Z3075,Z7558,Z3075,Z3075⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4813 u8 8),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1140,Z6684,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R (R (R Z7159 u52 52) u71 71) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3271,(R Z7698 u108 108),Z3271,Z3271⟩⟩,⟨⟨Z602,(R Z5060 u78 78),Z602,Z602⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6816,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 Z2465 112),Z7282,(R u112 Z2465 112),(R u112 Z2465 112)⟩,Z3521⟩,⟨⟨(R Z798 u8 8),Z5606,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1499,Z6926,Z1499,Z1499⟩,⟨Z2833,Z7405,Z2833,Z2833⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4638,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,Z6350,Z1070,Z1070⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z7056 u71 71),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u121 Z3144 121),Z7599,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u104 Z399 104),(R Z4860 u8 8),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1183,Z6729,Z1183,Z1183⟩,⟨Z2211,Z7187,Z2211,Z2211⟩,⟨(R u112 Z3309 112),(R (R (R Z7778 u52 52) u108 108) u116 116),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R Z665 u78 78),(R Z5119 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1378 91),Z6854,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2541,(R Z7313 u108 108),Z2541,Z2541⟩,Z3603⟩,⟨⟨(R u1 Z849 1),Z5956,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1519,(R Z6952 u108 108),Z1519,Z1519⟩,⟨(R Z2881 u52 52),Z7438,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4743 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,Z6452,Z1102,Z1102⟩,⟨(R u98 Z1848 98),(R Z7081 u71 71),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3194,(R (R Z7627 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z482,(R Z4910 u78 78),Z482,Z482⟩,⟨(R Z1222 u8 8),Z6758,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2307 101),(R (R Z7223 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3382,(R (R (R Z7819 u52 52) u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z5190 u78 78),Z683,Z683⟩,⟨(R u27 Z1400 27),(R (R Z6879 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2645 u116 116),(R Z7346 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3749⟩,⟨⟨Z918,Z6048,Z918,Z918⟩,⟨(R Z1547 u78 78),(R Z6975 u108 108),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2934 121),Z7489,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4773 u8 8),Z175,Z175⟩,⟨Z1124,(R (R (R Z6638 u52 52) u108 108) u116 116),Z1124,Z1124⟩,⟨(R u101 Z1995 101),(R Z7116 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3233,(R Z7668 u108 108),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z548 91),Z4952,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1244,(R (R Z6789 u52 52) u116 116),Z1244,Z1244⟩,⟨Z2382,Z7259,Z2382,Z2382⟩,⟨Z3449,(R (R Z7838 u52 52) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z751,Z5428,Z751,Z751⟩,⟨Z1467,Z6905,Z1467,Z1467⟩,⟨Z2784,Z7383,Z2784,Z2784⟩,Z3858⟩,⟨⟨(R u91 Z967 91),(R Z6112 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1591 91),Z7006,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2975 121),Z7519,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4514,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u116 116),Z6298,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1648,Z7034,Z1648,Z1648⟩,⟨(R Z3101 u108 108),(R (R Z7563 u52 52) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z4818 u8 8),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1144,(R (R Z6696 u52 52) u116 116),Z1144,Z1144⟩,⟨Z2130,(R Z7166 u71 71),Z2130,Z2130⟩,⟨Z3279,(R Z7712 u108 108),Z3279,Z3279⟩⟩,⟨⟨(R Z613 u108 108),(R Z5068 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1344,(R (R Z6825 u52 52) u116 116),Z1344,Z1344⟩,⟨(R u112 (R u104 Z2475 104) 112),Z7286,(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,Z3545⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z5747,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1504,Z6931,Z1504,Z1504⟩,⟨Z2845,(R Z7416 u108 108),Z2845,Z2845⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,(R Z6376 u108 108),Z1089,Z1089⟩,⟨Z1765,(R (R (R Z7064 u52 52) u71 71) u116 116),Z1765,Z1765⟩,⟨Z3158,(R Z7613 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z417 1),(R Z4867 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1197 u71 71),(R Z6733 u71 71),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R Z2221 u108 108),(R Z7195 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3326,(R (R Z7783 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z670,(R Z5125 u78 78),Z670,Z670⟩,⟨(R u91 Z1383 91),(R Z6866 u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u98 Z2584 98),Z7323,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3616⟩,⟨⟨(R u65 Z868 65),Z5984,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1525,Z6956,Z1525,Z1525⟩,⟨Z2889,Z7458,Z2889,Z2889⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4749 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,(R Z6506 u108 108),Z1106,Z1106⟩,⟨(R u101 Z1896 101),(R (R Z7088 u71 71) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z3201,Z7632,Z3201,Z3201⟩⟩,⟨⟨Z499,(R Z4916 u78 78),Z499,Z499⟩,⟨Z1230,Z6762,Z1230,Z1230⟩,⟨(R u101 Z2316 101),Z7229,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3388,(R (R (R Z7823 u52 52) u108 108) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z687,Z5197,Z687,Z687⟩,⟨(R u91 Z1422 91),Z6883,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2736 101),(R Z7363 u108 108),(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3754⟩,⟨⟨Z925,Z6058,Z925,Z925⟩,⟨(R Z1551 u78 78),Z6979,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 Z2938 121),(R (R Z7497 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨Z186,(R Z4780 u8 8),Z186,Z186⟩,⟨Z1128,(R Z6650 u108 108),Z1128,Z1128⟩,⟨(R u104 Z2044 104),(R (R (R Z7124 u52 52) u71 71) u116 116),(R u104 Z2044 104),(R u104 Z2044 104)⟩,⟨Z3245,Z7673,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z557 91),Z4964,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1248,(R Z6799 u108 108),Z1248,Z1248⟩,⟨(R (R Z2407 u39 39) u48 48),Z7263,(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨Z3472,(R (R Z7844 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z763,Z5443,Z763,Z763⟩,⟨Z1476,Z6911,Z1476,Z1476⟩,⟨Z2797,(R (R Z7388 u52 52) u116 116),Z2797,Z2797⟩,Z3868⟩,⟨⟨(R u91 Z977 91),(R Z6152 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1598 91),(R Z7017 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2979 121),Z7536,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R Z6322 u108 108),Z1042,Z1042⟩,⟨Z1655,(R Z7038 u71 71),Z1655,Z1655⟩,⟨(R u57 Z3106 57),Z7572,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z390,(R Z4836 u8 8),Z390,Z390⟩,⟨Z1148,Z6717,Z1148,Z1148⟩,⟨(R u98 Z2160 98),Z7173,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z3294,(R Z7716 u108 108),Z3294,Z3294⟩⟩,⟨⟨(R Z617 u108 108),(R Z5084 u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1351,(R Z6832 u108 108),Z1351,Z1351⟩,⟨(R u112 (R Z2484 u108 108) 112),Z7290,(R u112 (R Z2484 u108 108) 112),(R u112 (R Z2484 u108 108) 112)⟩,Z3550⟩,⟨⟨(R u112 Z812 112),Z5751,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1509,Z6940,Z1509,Z1509⟩,⟨Z2856,Z7423,Z2856,Z2856⟩,(R Z4026 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4733 u8 8) u78 78),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1094,Z6406,Z1094,Z1094⟩,⟨Z1811,(R Z7069 u71 71),Z1811,Z1811⟩,⟨Z3174,(R Z7617 u108 108),Z3174,Z3174⟩⟩,⟨⟨(R u65 Z443 65),(R Z4900 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,(R Z6743 u71 71),Z1201,Z1201⟩,⟨Z2231,Z7199,Z2231,Z2231⟩,⟨Z3353,Z7788,Z3353,Z3353⟩⟩,⟨⟨Z675,(R Z5140 u78 78),Z675,Z675⟩,⟨(R u91 Z1388 91),(R (R Z6870 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2589 u116 116),Z7330,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3645⟩,⟨⟨Z894,Z6006,Z894,Z894⟩,⟨Z1530,Z6962,Z1530,Z1530⟩,⟨Z2900,(R Z7471 u108 108),Z2900,Z2900⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4757 u8 8) u78 78),Z161,Z161⟩,⟨Z1110,(R (R Z6518 u52 52) u116 116),Z1110,Z1110⟩,⟨(R u101 Z1903 101),(R (R Z7100 u71 71) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z3205,(R (R Z7639 u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨(R Z508 u78 78),Z4921,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1234,Z6773,Z1234,Z1234⟩,⟨Z2325,(R (R Z7234 u52 52) u116 116),Z2325,Z2325⟩,⟨Z3415,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z691,Z5231,Z691,Z691⟩,⟨(R u91 Z1426 91),(R Z6892 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2745 101),Z7367,(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3811⟩,⟨⟨Z931,Z6080,Z931,Z931⟩,⟨(R u27 Z1559 27),Z6986,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2942 121),(R Z7505 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4202⟩⟩,⟨⟨⟨Z191,(R Z4788 u8 8),Z191,Z191⟩,⟨Z1132,Z6662,Z1132,Z1132⟩,⟨(R u112 (R u104 Z2055 104) 112),(R Z7143 u71 71),(R u112 (R u104 Z2055 104) 112),(R u112 (R u104 Z2055 104) 112)⟩,⟨Z3260,Z7677,Z3260,Z3260⟩⟩,⟨⟨Z576,Z4971,Z576,Z576⟩,⟨Z1252,Z6804,Z1252,Z1252⟩,⟨(R u112 Z2414 112),(R (R (R Z7274 u52 52) u108 108) u116 116),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3491,Z7852,Z3491,Z3491⟩⟩,⟨⟨(R Z774 u71 71),Z5456,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1483,Z6915,Z1483,Z1483⟩,⟨(R Z2804 u102 102),(R (R Z7393 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3880⟩,⟨⟨Z989,(R Z6164 u71 71),Z989,Z989⟩,⟨Z1622,(R Z7021 u108 108),Z1622,Z1622⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7549 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27002 ok27002)
