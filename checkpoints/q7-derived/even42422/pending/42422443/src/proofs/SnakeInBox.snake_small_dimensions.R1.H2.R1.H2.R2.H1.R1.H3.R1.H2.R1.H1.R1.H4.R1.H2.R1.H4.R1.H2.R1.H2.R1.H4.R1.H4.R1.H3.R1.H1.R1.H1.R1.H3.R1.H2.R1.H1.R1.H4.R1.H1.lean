import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s40931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482761497348356702400) (lf 107762877497376) (lf 57349)) (node (lf 106113677910161) (lf 1026927929504596020) (lf 106113677910161) (lf 106113677910161)) (node (lf 6778691653) (lf 1112496869495832588) (lf 6778691653) (lf 6778691653)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113811198713999) (lf 3350935) (lf 8781541999571487998020) (lf 113811198713999)) (node (lf 1433647) (lf 1008889889079164952) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 107757508788275) (lf 14966972559) (lf 14966972559)) (node (lf 13503516619794991923246) (lf 8781713105571002810380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546515) (lf 3391859) (lf 1071984262045827152) (lf 10671546515)) (node (lf 516153) (lf 1144050654458658936) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 1153057309057876060) (lf 14967070875) (lf 14967070875)) (node (lf 16980582645) (lf 9445732842930482954254) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361549) (lf 1135014318682636312) (lf 10537361549) (lf 10537361549)) (node (lf 16980025501) (lf 1144052852273938476) (lf 16980025501) (lf 16980025501)) (node (lf 53332555735073) (lf 8117360100739585015816) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719069) (lf 8707854076080038838292) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 122056528871456) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 1026927930309902400) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7047012421) (lf 1112496869630050318) (lf 7047012421) (lf 7047012421)) (node (lf 136905372803301) (lf 8781370831999322030092) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 720655664502898824) (lf 3195211) (lf 8560280149878373056580) (lf 720655664502898824)) (node (lf 16040452263) (lf 131951999713310) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 1153057307447263300) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372022478413690945710) (lf 8707556835206096961550) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84122774184073) (lf 3416479) (lf 140753461313646) (lf 84122774184073)) (node (lf 2023591) (lf 954848888547016732) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 8559919828922833928200) (lf 123709890978005) (lf 123709890978005)) (node (lf 2089207) (lf 6493974571253223391252) (lf 2089207) (lf 2089207))) (node (node (lf 34636831121435) (lf 1135014318951071772) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523341871) (lf 1080987070233313366) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 8707754990291166740488) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985967) (lf 8707655920994969059354) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 8117450194722365145136) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 1008923977362178134) (lf 15503515783) (lf 15503515783)) (node (lf 1679555) (lf 9933086740) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 8781532961585907662860) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220629) (lf 3490139) (lf 122059079008326) (lf 1220629)) (node (lf 106114751783081) (lf 954865385248292922) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002017000365523092) (lf 1062958375723958342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007733) (lf 7305793436785970806798) (lf 1007733) (lf 1007733))) (node (node (lf 85232590831888008332066826) (lf 107214061830190) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 1080956280149180446) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 6493920521460625080328) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056315) (lf 8781442893991406600212) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326799) (lf 954870334661230632) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862469153) (lf 1144052859924365436) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497681093) (lf 8191345235418162102280) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841377) (lf 8781541976481743814682) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1155085) (lf 3391797) (lf 129754184122416) (lf 1155085)) (node (lf 11879653513) (lf 131956697751652) (lf 11879653513) (lf 11879653513)) (node (lf 1062970472097415308) (lf 1112496870838009888) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1639378441399468076) (lf 120955675049996) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 117108525703317) (lf 3539301) (lf 14764703824) (lf 117108525703317)) (node (lf 434227) (lf 1008923973939626070) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 14764925020) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 990869989521752078) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 138551552508028) (lf 15944730714125) (lf 15944730714125)) (node (lf 16845889723) (lf 131954280759340) (lf 16845889723) (lf 16845889723)) (node (lf 122610245099679) (lf 8117261021547782684680) (lf 122610245099679) (lf 122610245099679)) (node (lf 2072701) (lf 9445624759837960749076) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 138551552344108) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559265) (lf 1112497968739041288) (lf 17248559265) (lf 17248559265)) (node (lf 61029942616135) (lf 78074720927756) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358904033) (lf 8560289133987883630618) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 90119) (lf 3227913) (lf 8781532972581023940640) (lf 90119)) (node (lf 106113677893785) (lf 1135014320561684532) (lf 106113677893785) (lf 106113677893785)) (node (lf 125358554259650) (lf 1112497969007476748) (lf 125358554259650) (lf 125358554259650)) (node (lf 66527500754985) (lf 84671790792716) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927837191354318991) (lf 3506497) (lf 999906875724660804) (lf 927837191354318991)) (node (lf 61026184060943) (lf 85771571003420) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 13154803780) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 7305577264003856629774) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642887) (lf 3252619) (lf 129757136912476) (lf 14429642887)) (node (lf 1515699) (lf 1080956279746527256) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 1153057309192093790) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 8781713106670514438158) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813397) (lf 107212853051420) (lf 10805813397) (lf 10805813397)) (node (lf 138551351525532) (lf 1080987067951611956) (lf 138551351525532) (lf 138551351525532)) (node (lf 12987084341976316379168) (lf 882780299124572168) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 17249050845) (lf 8781650059574266019860) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1543626759) (lf 3326229) (lf 8191345248612301635616) (lf 1543626759)) (node (lf 15302295720) (lf 1116999922857476160) (lf 15302295720) (lf 15302295720)) (node (lf 7047012361) (lf 135799216144398) (lf 7047012361) (lf 7047012361)) (node (lf 9150666052579048063144) (lf 8117360102938608271372) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 792721505079361672) (lf 3178833) (lf 9445732872617296904260) (lf 792721505079361672)) (node (lf 131403384938639) (lf 92368640770088) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 135802974240838) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419363561) (lf 87970459942926) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094446217) (lf 3359103) (lf 9445732885811436437596) (lf 101715094446217)) (node (lf 4362543157) (lf 8264925057125391384604) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 5460875831733246869512) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259515496) (lf 87970862596116) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 52229017165839) (lf 954870333990141982) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 1135039062526099552) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520133) (lf 990866690986868744) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358887615) (lf 107762474844186) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 84122371432583) (lf 3277089) (lf 891809488611885104) (lf 84122371432583)) (node (lf 57727649128457) (lf 1117010368419266646) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794255) (lf 1112496870435356698) (lf 1794255) (lf 1794255)) (node (lf 16846282987) (lf 8117459182130410602508) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 3277149) (lf 140750776959046) (lf 46732801187861)) (node (lf 132504104607919) (lf 1116994971833925690) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104419007622332438) (lf 974928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811091) (lf 8191237152325639897102) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 107215269789760) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1135039058096914462) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 81372987424776) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 8117450179329202356244) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 1035935127954047016) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268019740704) (lf 666607515064238088) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307766132933) (lf 8560289124092278980616) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023611969) (lf 1062934181703188506) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9887652997285959254020) (lf 3522869) (lf 8560280138883256778800) (lf 9887652997285959254020)) (node (lf 15637749897) (lf 131956831969382) (lf 15637749897) (lf 15637749897)) (node (lf 7449747535) (lf 12013797408) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590605) (lf 130851279847436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954848893111279762) (lf 3539303) (lf 15972810832) (lf 954848893111279762)) (node (lf 1532083) (lf 1035951069262037088) (lf 1532083) (lf 1532083)) (node (lf 6376087635) (lf 15570231400) (lf 6376087635) (lf 6376087635)) (node (lf 1728691) (lf 120955809267726) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521685) (lf 878294296514854936) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325083) (lf 1008922871206674476) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 8781343808202534502408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020102025499227619436) (lf 1044916484390387732) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 53330676293661) (lf 954870335063883822) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 9127223304) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643271) (lf 5682263784414951669772) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 9445777885523826507802) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 8117459193125526880288) (lf 1204359)) (node (lf 123708011454621) (lf 1008913531397734458) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 1112511163147206668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258153) (lf 8781343810401557757964) (lf 7047258153) (lf 7047258153))) (node (node (lf 97316511015053) (lf 3195205) (lf 1153029265336959044) (lf 97316511015053)) (node (lf 12819243183) (lf 1026906486611935260) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 1112510067393658948) (lf 14698602707) (lf 14698602707)) (node (lf 132507191861423) (lf 8781316789903305113614) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 18143619751945) (lf 3449251) (lf 129757271130206) (lf 18143619751945)) (node (lf 2023609) (lf 1080987066072563736) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 5903588682303826657288) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 7305604288900155785236) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832378013) (lf 954870333855924252) (lf 14832378013) (lf 14832378013)) (node (lf 4362592315) (lf 9150593972437638709312) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 8560172030501967134728) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980484317) (lf 7305631313796454940698) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 9445723845626832846880) (lf 10134560903)) (node (lf 1368103) (lf 1008922871206674443) (lf 1368103) (lf 1368103)) (node (lf 7047094281) (lf 882803943187972116) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621449384) (lf 9445525676248111906828) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1812127763) (lf 3342673) (lf 13288210502) (lf 1812127763)) (node (lf 26941189365801) (lf 117657408553004) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 16577511494) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347121) (lf 7231916388498450808846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828750302635278484) (lf 3506559) (lf 8781695136252470034526) (lf 828750302635278484)) (node (lf 4362543145) (lf 1080981568782778396) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 78074452492296) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872528070710259417144) (lf 8781370836397368541204) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86441664369572614550765582) (lf 131954482855966) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 9372081019704308629600) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 1071931485487497224) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140203773386943) (lf 8707745992987516633114) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 756688309946753158) (lf 3457321) (lf 11811815472) (lf 756688309946753158)) (node (lf 89464347826477860678582280) (lf 1035951072684589152) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925339) (lf 135800021450778) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 8781541968785162420236) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 9445723866517553774662) (lf 83418980840614172431630340)) (node (lf 132503030800529) (lf 1116998270368809024) (lf 132503030800529) (lf 132503030800529)) (node (lf 118211661586583) (lf 120954265763920) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 9445615749340171108366) (lf 2056437) (lf 2056437))) (node (node (lf 981871590655615122) (lf 123154966773827) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 8486529186987256873000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 8707529810309797806088) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 8781532965983954173972) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104918) (lf 1144021519011135528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 806232303356608520) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 8707908112678497615880) (lf 15638241477) (lf 15638241477)) (node (lf 70926620958785) (lf 122056126218266) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 112160656195725) (lf 3473719) (lf 8781650074967428808752) (lf 112160656195725)) (node (lf 128105521160329) (lf 136355549569144) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181903) (lf 12013928496) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399416012) (lf 8707854071681992327180) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1237015) (lf 3342701) (lf 1062970465587003472) (lf 1237015)) (node (lf 1387172460663054386) (lf 1144037460319125600) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8255135771) (lf 15838666860) (lf 8255135771) (lf 8255135771)) (node (lf 8121131109) (lf 130851414065166) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478164982626875817996) (lf 878307490654584856) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953542813) (lf 131956428505132) (lf 12953542813) (lf 12953542813)) (node (lf 1843297) (lf 87970057289736) (lf 1843297) (lf 1843297)) (node (lf 14020102025498824900700) (lf 120956211920916) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10625756967207516225564) (lf 131954482987054) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 581699) (lf 990866690986631176) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 7305577262904345001996) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956250817) (lf 792721500716531744) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 872488965) (lf 3211535) (lf 1044923081460154400) (lf 872488965)) (node (lf 123708011454609) (lf 1135014320964337722) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 1112485874513608718) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608659625) (lf 87970325725196) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520417976457) (lf 3162439) (lf 129755526299716) (lf 88520417976457)) (node (lf 105015240155279) (lf 1144000076923781148) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 1112516664463523908) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 693632413309550606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428900450345598996) (lf 3187075) (lf 130857453863016) (lf 10330428900450345598996)) (node (lf 1564839) (lf 8264852999531353325596) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 630578719991365640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1040503) (lf 8191048004439824875540) (lf 1040503) (lf 1040503))) (node (node (lf 14832345229) (lf 1035935127148740636) (lf 14832345229) (lf 14832345229)) (node (lf 4228341807) (lf 1135039060378615872) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668512) (lf 108860778528776) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023726655) (lf 7305703371390492999706) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11208351879) (lf 3277083) (lf 9445732852826087604256) (lf 11208351879)) (node (lf 11745435815) (lf 131955624009812) (lf 11745435815) (lf 11745435815)) (node (lf 647179) (lf 1112497969544347668) (lf 647179) (lf 647179)) (node (lf 8255283307) (lf 8117450174931155845132) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403111059) (lf 3359063) (lf 1062958370958999622) (lf 10403111059)) (node (lf 1369121227842879528) (lf 136349106503724) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098999269653364932) (lf 1044943972181000243) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587504) (lf 8117360104038119899150) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 107212853870620) (lf 8781713156148537688168) (lf 1269787)) (node (lf 8120639529) (lf 1117024659453181980) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 8707502788712033533960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445854497302812360888) (lf 96766955749396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326811) (lf 878297596123529256) (lf 122606352326811) (lf 122606352326811)) (node (lf 9371810785588751483038) (lf 1135039062794535012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418583777348) (lf 127552476479496) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9445881518900173848766) (lf 108861986488346) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92369178460297) (lf 3211569) (lf 1071953475720052784) (lf 92369178460297)) (node (lf 97318121824393) (lf 1117015865977405536) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758931085) (lf 990890334647713818) (lf 13758931085) (lf 13758931085)) (node (lf 68726792429613) (lf 999876089399083020) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108257235091) (lf 3514795) (lf 8707908146763358076998) (lf 117108257235091)) (node (lf 1080969475564880016) (lf 1026937272937513044) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1108003719927611542) (lf 127555362160720) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 8191246159524894654478) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 16107307019) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909018) (lf 9150620980841263448104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862871) (lf 7231817306008113594376) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 8117459186528457113620) (lf 17114816731) (lf 17114816731))) (node (node (lf 1318945) (lf 125357412614188) (lf 1318945) (lf 1318945)) (node (lf 12953526433) (lf 1112496869227397128) (lf 12953526433) (lf 12953526433)) (node (lf 16443547845) (lf 6493893502061884063756) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002305) (lf 140747824168986) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9961593105863866925062) (lf 3391803) (lf 8117459212916736180292) (lf 9961593105863866925062)) (node (lf 15704998062) (lf 1144050657881211000) (lf 15704998062) (lf 15704998062)) (node (lf 14966972615) (lf 891820483057057843) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 8781650055176219508748) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268893331) (lf 3309935) (lf 1062971565098647632) (lf 10268893331)) (node (lf 16443187381) (lf 136355549151352) (lf 16443187381) (lf 16443187381)) (node (lf 16846135515) (lf 17181892736) (lf 16846135515) (lf 16846135515)) (node (lf 8389566549) (lf 8707854072781503954958) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682651) (lf 1035935126880305176) (lf 121506840682651) (lf 121506840682651)) (node (lf 16980074653) (lf 138554572242988) (lf 16980074653) (lf 16980074653)) (node (lf 70925010329681) (lf 8707583853505326350344) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067180253) (lf 130851816718356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863954589) (lf 878304193998700596) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630403) (lf 1112516660436992008) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 8707529812508821061644) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171700928) (lf 8707655924293503942688) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8117450185926272122912) (lf 90117)) (node (lf 123705863954577) (lf 1035935128759353396) (lf 123705863954577) (lf 123705863954577)) (node (lf 11953940565910645915652) (lf 891789696731340812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274597) (lf 7231817308207136849932) (lf 7047274597) (lf 7047274597))) (node (node (lf 783713206245908614) (lf 3375425) (lf 9445624786226239815748) (lf 783713206245908614)) (node (lf 26941189316623) (lf 131951597060120) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 107764152664132) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 5682263785514463297550) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429642899) (lf 3424627) (lf 1153049056546455632) (lf 14429642899)) (node (lf 516119) (lf 1144052853481914492) (lf 516119) (lf 516119)) (node (lf 14698569883) (lf 1112519964743286878) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 8707908115977032499214) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572230797) (lf 1144021517937393688) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565599989916) (lf 1080966176827719726) (lf 105565599989916) (lf 105565599989916)) (node (lf 70925010313249) (lf 8560081958509419560968) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249050869) (lf 8781641052375011262484) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 127554087092256) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 1035935129564659776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4765294601) (lf 891790799531458574) (lf 4765294601) (lf 4765294601)) (node (lf 132506789388457) (lf 7231916387398939181068) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 792713258540826760) (lf 3260747) (lf 8707854102468317904964) (lf 792713258540826760)) (node (lf 12819226767) (lf 1116979578671136798) (lf 12819226767) (lf 12819226767)) (node (lf 64327672045589) (lf 108857020432435) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 6493974567954688507918) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954929289) (lf 3441021) (lf 8560289170271767347292) (lf 88520954929289)) (node (lf 2023575) (lf 1008892084880769052) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 8707493781512778776584) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023655) (lf 7231844334202947633172) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 1144021518205829148) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341855) (lf 1080989269927690336) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 8781541966586139164680) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985951) (lf 8781442897289941483546) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1122313) (lf 3490079) (lf 8191237171017337569328) (lf 1122313)) (node (lf 1035923583082487942) (lf 1026938375871692886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1794253) (lf 990890334245060628) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 9445615748240659480588) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3178845) (lf 127556637229126) (lf 29139004497941)) (node (lf 97318524493969) (lf 1008908580776837178) (lf 97318524493969) (lf 97318524493969)) (node (lf 1098999269653250196) (lf 1112518863621029958) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 958563) (lf 882783597659455502) (lf 958563) (lf 958563))) (node (node (lf 85232590957989897477251082) (lf 107214464483380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 131951998894110) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 7231790284410349322248) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849851) (lf 7305793440084505690132) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365609119) (lf 963877533915988008) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806208975238511067168) (lf 1466487) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676963) (lf 8560280116893024223240) (lf 15906676963) (lf 15906676963)) (node (lf 70927023841345) (lf 10335420442) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1206980094170578948) (lf 3424565) (lf 130853695766576) (lf 1206980094170578948)) (node (lf 15637815465) (lf 1117018065000661092) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 891811143248035872) (lf 1695823) (lf 1695823)) (node (lf 139104127639781) (lf 122055186694156) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117110136316053) (lf 3359079) (lf 14898937936) (lf 117110136316053)) (node (lf 483379) (lf 1026938372449140822) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 16577708126) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 1044913185855504398) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069845) (lf 139651064135806) (lf 51129237069845) (lf 51129237069845)) (node (lf 1532059) (lf 1116998268757737516) (lf 1532059) (lf 1532059)) (node (lf 140202699579551) (lf 8191047997842755108872) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 9932767252) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53330676293663) (lf 139651063988268) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288670369) (lf 74772159815688) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798886) (lf 8190993956846249820172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358904001) (lf 8707863086577828479002) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 9445615759235775758368) (lf 155655)) (node (lf 123705863938201) (lf 1144021519816441908) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026937276964839618) (lf 135799081926668) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047274537) (lf 8117261023746805940236) (lf 7047274537) (lf 7047274537))) (node (node (lf 927837191354310790) (lf 3522881) (lf 1044942872669454404) (lf 927837191354310790)) (node (lf 61026049777679) (lf 864776900026302492) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 13154312260) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 666610815545278478) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 130856648556636) (lf 7895918115861830975622)) (node (lf 1564857) (lf 131951596240920) (lf 1564857) (lf 1564857)) (node (lf 68725987057755) (lf 1153057309863182440) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549845) (lf 5903651739295679725588) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682645) (lf 878300893853155356) (lf 121506840682645) (lf 121506840682645)) (node (lf 138550948823196) (lf 1144046258828066868) (lf 138550948823196) (lf 138550948823196)) (node (lf 141302345490653) (lf 107761266884616) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664527069) (lf 8707908119275567382548) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3375385) (lf 8560280130087163756576) (lf 2617368583)) (node (lf 1867944) (lf 1135014321366990912) (lf 1867944) (lf 1867944)) (node (lf 7047094341) (lf 12013649934) (lf 7047094341) (lf 7047094341)) (node (lf 1080992019110461608) (lf 8191147079233580695564) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 3211601) (lf 8707908145663846449220) (lf 1204243)) (node (lf 131404458745999) (lf 1134999474738790440) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 13288128563) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 8117288046444081840142) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715631349897) (lf 3383707) (lf 8707908158857985982556) (lf 101715631349897)) (node (lf 3825639465) (lf 7822284264148849655836) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 5682236760618164142088) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 8117288049742616723476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 17044242358287) (lf 963877533244899358) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114341567) (lf 1144046261780856928) (lf 17114341567) (lf 17114341567)) (node (lf 64328745951333) (lf 999873890375827464) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358756543) (lf 8117450182627737239578) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92918464454791) (lf 3326241) (lf 108863462883376) (lf 92918464454791)) (node (lf 10920724719606218145800) (lf 1135024766928781398) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925327) (lf 891797393312735258) (lf 1925327) (lf 1925327)) (node (lf 1958123) (lf 8191246158425383026700) (lf 1958123) (lf 1958123))) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 8191345269503022563398) (lf 83417800140907063963435012)) (node (lf 132503030849681) (lf 1135009370343440442) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104422856248573974) (lf 2023504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 679987) (lf 8560172033800502018062) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 116561319952468) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416524441) (lf 1144046257351671838) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451415) (lf 8117233999950018412552) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523833435) (lf 8191237155624174780436) (lf 8523833435) (lf 8523833435))) (node (node (lf 122608365592719) (lf 131954482937896) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575601) (lf 806225706286743560) (lf 12953575601) (lf 12953575601)) (node (lf 15906709733) (lf 8707863076682223829000) (lf 15906709733) (lf 15906709733)) (node (lf 70926889590881) (lf 1071941381092147226) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10470162573) (lf 3359031) (lf 8707854091473201627184) (lf 10470162573)) (node (lf 101716705222793) (lf 1117019164512288870) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465167) (lf 16577200160) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007368016167116) (lf 140746884644876) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087250813074) (lf 3178861) (lf 17180917840) (lf 954862087250813074)) (node (lf 1466515) (lf 131956428898400) (lf 1466515) (lf 1466515)) (node (lf 8255168603) (lf 16577790056) (lf 8255168603) (lf 8255168603)) (node (lf 9224480056518695862450) (lf 122055320911886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521677) (lf 107212584615960) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845889723) (lf 131955623100460) (lf 16845889723) (lf 16845889723)) (node (lf 9371954918371161129118) (lf 6493974564656153624584) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14020102025499227619420) (lf 1062930883168305172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 53330676293657) (lf 1008913530592428078) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 12013600776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777095) (lf 5903624713299868942348) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224686305) (lf 8781713113267584204826) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 10738073632) (lf 1597575)) (node (lf 106113677861009) (lf 1026927929907249210) (lf 106113677861009) (lf 106113677861009)) (node (lf 127008023044231) (lf 1112516660705427468) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032745) (lf 9445426597056309575692) (lf 8121032745) (lf 8121032745))) (node (node (lf 88520417992841) (lf 3227973) (lf 120959433146436) (lf 88520417992841)) (node (lf 11879702671) (lf 131951865495580) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 999906881429028932) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 6493947546356924235790) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 31338296188949) (lf 3473785) (lf 130856782774366) (lf 31338296188949)) (node (lf 1564851) (lf 1135039057694261272) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 6493884492663606050824) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 693635711844433940) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537312397) (lf 963877533110681628) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 9298167925027583557696) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 8781532959386884407304) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131228) (lf 87971265249306) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3162395) (lf 8560289137286418513952) (lf 11208302727)) (node (lf 3154452519) (lf 1008922877850550356) (lf 3154452519) (lf 3154452519)) (node (lf 1477237857080344584) (lf 1112496870032703508) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1925227) (lf 7305793435686459179020) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3391829) (lf 990900775847329862) (lf 10134659219)) (node (lf 35737416622125) (lf 123154966773804) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 990900781685899334) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314353) (lf 7305703364793423233038) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 828746454143238280) (lf 3539327) (lf 8781713150650979549278) (lf 828746454143238280)) (node (lf 4362543129) (lf 8486511165991677591580) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 8117206978352254140424) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303956283625) (lf 7231916391796985692180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357615255) (lf 1116999920575774750) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 1080990369707769956) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418583777378) (lf 1152996279988125704) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445881521099734106334) (lf 8781532969282489057306) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 83572548509830) (lf 3522857) (lf 990888681219424304) (lf 83572548509830)) (node (lf 11879653543) (lf 131956428505099) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398220994) (lf 10335182874) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68726792478821) (lf 9445624755439914237964) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371454885892) (lf 3342687) (lf 8560289158177139441734) (lf 83418980840616371454885892)) (node (lf 132504104607889) (lf 1135012668878323776) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 135804450734160) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 891790796914212878) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 123158389719136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 1080989266169593896) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 8781316786604770230280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 9445615752638705991700) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104910) (lf 107214463729708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197744817) (lf 1112477078017802248) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079493) (lf 8781695088973470040072) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 127553684439066) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13691486349) (lf 3506487) (lf 8707908134668730171440) (lf 13691486349)) (node (lf 8560118009301034123400) (lf 138554572824700) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449862223) (lf 11812134960) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930598604) (lf 8781641047976964751372) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080579607) (lf 3162479) (lf 1071977664975962192) (lf 2080579607)) (node (lf 11363716797751741530132) (lf 131956697333860) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825608357357961242) (lf 16577822828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131093) (lf 140747018862606) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223397525) (lf 954870333587488792) (lf 88521223397525) (lf 88521223397525)) (node (lf 16980123835) (lf 1135030259721961516) (lf 16980123835) (lf 16980123835)) (node (lf 53332690051153) (lf 8117288043145546956808) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768237) (lf 122055723565076) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516225560) (lf 1116999921649516590) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 680003) (lf 990890333439754248) (lf 680003) (lf 680003)) (node (lf 127008828350631) (lf 666609716033650700) (lf 127008828350631) (lf 127008828350631)) (node (lf 141303956119745) (lf 96767761055776) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1409359877) (lf 3260687) (lf 1071944679627030560) (lf 1409359877)) (node (lf 8264866511433774596240) (lf 954870336271843392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1035945575395639430) (lf 882783596854009870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 8117288045344570212364) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97316510998665) (lf 3375433) (lf 130855037943876) (lf 97316510998665)) (node (lf 131404458762415) (lf 963857191340261406) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 1062957276212330564) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855513644349823500462) (lf 84671925010446) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 140753058660456) (lf 10330428896601853558792)) (node (lf 1564823) (lf 1080950782456741916) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 76974940848136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974951) (lf 8559982885914686996500) (lf 974951) (lf 974951))) (node (node (lf 8117288054694580748428) (lf 131951864864796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228341791) (lf 1144046259633373248) (lf 4228341791) (lf 4228341791)) (node (lf 140752589652128) (lf 8117459179931387346952) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023595583) (lf 96767358402586) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13355835527) (lf 3326235) (lf 8781713116566119088160) (lf 13355835527)) (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 81369229582356) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 8191237151226128269324) (lf 7449960547) (lf 7449960547))) (node (node (lf 14161207443) (lf 3408215) (lf 1071965570347958342) (lf 14161207443)) (node (lf 1369129474381430828) (lf 138548129792044) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990909030104334484) (lf 1044943977214443590) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837104) (lf 8560081961807954444302) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 32437673631771) (lf 107212988088350) (lf 9445795942803289505896) (lf 32437673631771)) (node (lf 8120639513) (lf 1135039057962696732) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 8781289765007005958152) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284664) (lf 8117360107336654782484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 878300894658461736) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 1117024664419237990) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 129751499767816) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 8117459189826991996954) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 106507) (lf 3309873) (lf 120958090969136) (lf 106507)) (node (lf 128104984289447) (lf 1135030264486920288) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906611405) (lf 1112511164086730778) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517284) (lf 1044912086343876620) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 117108525670547) (lf 3375461) (lf 8781695123058330501190) (lf 117108525670547)) (node (lf 8855301943827497287824) (lf 1117009265485086804) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108007568553853078) (lf 135805524607056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 8707754993589701623822) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 16107307075) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414197357163462682) (lf 1117024660258488360) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 123710025162911) (lf 7305604282303086018568) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 8560181044298291658772) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022470681) (lf 16106676268) (lf 18144022470681) (lf 18144022470681)) (node (lf 17248559289) (lf 891787497708085256) (lf 17248559289) (lf 17248559289)) (node (lf 9003074085041039229124) (lf 7231763265011608305676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969585) (lf 8191345245313766752282) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9961593105864873598986) (lf 3440955) (lf 8191246189211708604484) (lf 9961593105864873598986)) (node (lf 1917114) (lf 1144052856904466556) (lf 1917114) (lf 1917114)) (node (lf 16040714439) (lf 891820490371940420) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 9445732841830971326476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671562903) (lf 3342703) (lf 1071978764487606352) (lf 10671562903)) (node (lf 1482901) (lf 138554572406908) (lf 1482901) (lf 1482901)) (node (lf 14832853147) (lf 999920075568562268) (lf 14832853147) (lf 14832853147)) (node (lf 8389566517) (lf 8781641049076476379150) (lf 8389566517) (lf 8389566517))) (node (node (lf 86322065875085) (lf 131951596429336) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953493661) (lf 139654083887148) (lf 12953493661) (lf 12953493661)) (node (lf 53332689952801) (lf 8781370829800298774536) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980599021) (lf 140747421515796) (lf 16980599021) (lf 16980599021))) (node (node (lf 88521357598865) (lf 878307492533633076) (lf 88521357598865) (lf 88521357598865)) (node (lf 1728707) (lf 1062947927477813256) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 8781316788803793485836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171569856) (lf 8781442900588476366880) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8191237162221244547104) (lf 155653)) (node (lf 123708011454623) (lf 131954483036212) (lf 123708011454623) (lf 123708011454623)) (node (lf 116561924366530) (lf 891811141905858572) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731273498665) (lf 7305604284502109274124) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 927828394321764486) (lf 3408193) (lf 13153992772) (lf 927828394321764486)) (node (lf 61026184060967) (lf 711654512695427100) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223439) (lf 107760126132292) (lf 6510223439) (lf 6510223439)) (node (lf 13503584176538181550126) (lf 5903624714399380570126) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671546503) (lf 3506547) (lf 122060555403356) (lf 10671546503)) (node (lf 319511) (lf 8264843990133075312664) (lf 319511) (lf 319511)) (node (lf 16846119067) (lf 1153043558988234803) (lf 16846119067) (lf 16846119067)) (node (lf 16712114389) (lf 8781695092272004923406) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832345243) (lf 878288799225069596) (lf 14832345243) (lf 14832345243)) (node (lf 138551351525556) (lf 1080987067548958766) (lf 138551351525556) (lf 138551351525556)) (node (lf 70925010214945) (lf 8781442887394336833544) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224653533) (lf 9445723839029763080212) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3227925) (lf 129753110380576) (lf 1105927)) (node (lf 15369412777) (lf 131954280783936) (lf 15369412777) (lf 15369412777)) (node (lf 7047094343) (lf 1112497969141694478) (lf 7047094343) (lf 7047094343)) (node (lf 136904835899561) (lf 7305703363693911605260) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 792721505079378060) (lf 3293515) (lf 8781641078763290329156) (lf 792721505079378060)) (node (lf 16040583343) (lf 1134993977180651550) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 108863664291910) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363565) (lf 7231844330904412749838) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520954912905) (lf 3473789) (lf 8707863122861712195676) (lf 88520954912905)) (node (lf 9076653869361316282518) (lf 131951864676380) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 121510733455517) (lf 8781280757807751200776) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023639) (lf 7305631310497920057364) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165847) (lf 878294296917508126) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953575611) (lf 1080990369439334496) (lf 12953575611) (lf 12953575611)) (node (lf 1053968771944571074) (lf 9445624753240890982408) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 141304358985919) (lf 7305793443383040573466) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2751668233) (lf 3178785) (lf 8560172052492199690288) (lf 2751668233)) (node (lf 1384489) (lf 1035945575126450262) (lf 1384489) (lf 1384489)) (node (lf 1925325) (lf 1112516661242298388) (lf 1925325) (lf 1925325)) (node (lf 1941739) (lf 891789697402585100) (lf 1941739) (lf 1941739))) (node (node (lf 46731190542357) (lf 3195229) (lf 129755660517446) (lf 46731190542357)) (node (lf 132503030849705) (lf 1026922979286351930) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 655411) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 107761669537806) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957988797898440714) (lf 107214867136570) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 1080969474288910366) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 7305577260705321746440) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615723) (lf 882786896194338836) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606218076303) (lf 1008913530189774888) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705568816) (lf 806221308240166920) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15369789637) (lf 8707854069482969071624) (lf 15369789637) (lf 15369789637)) (node (lf 70927023808609) (lf 999883785980477466) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1206988890263601156) (lf 3473717) (lf 140749300564016) (lf 1206988890263601156)) (node (lf 12416524425) (lf 1135032463510175844) (lf 12416524425) (lf 12416524425)) (node (lf 5436465223) (lf 98417028759584) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 127552744914956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 3408231) (lf 15570108496) (lf 117110136348821)) (node (lf 417811) (lf 1144031962760986710) (lf 417811) (lf 417811)) (node (lf 8255152219) (lf 15570108467) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 1071934784022380558) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 878287699444989976) (lf 51129237069837) (lf 51129237069837)) (node (lf 2056379) (lf 1135012667535654956) (lf 2056379) (lf 2056379)) (node (lf 9371954918371161194702) (lf 8559982879317617229832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 990873288056635412) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342732825) (lf 878300895061114926) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695665) (lf 74774777298952) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214755541699262988326) (lf 8707502790911056789516) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358772929) (lf 8781650062872800903194) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 891800692518862880) (lf 548871)) (node (lf 106113677893777) (lf 878307492936286266) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 12013633548) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 8191048000041778364428) (lf 8121032805) (lf 8121032805))) (node (node (lf 79724190736521) (lf 3547567) (lf 1062957271447371844) (lf 79724190736521)) (node (lf 91277957943850287122137102) (lf 954848892573876252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 16577495108) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 8559955861018387841038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 3408249) (lf 140752253354076) (lf 1253401)) (node (lf 1515687) (lf 1080962876816392216) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 5239505895649074839560) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549813) (lf 6493947549655459119124) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805813389) (lf 878304192388087836) (lf 10805813389) (lf 10805813389)) (node (lf 138551351476380) (lf 1080987068354265146) (lf 138551351476380) (lf 138551351476380)) (node (lf 123710025212065) (lf 8117450172732132589576) (lf 123710025212065) (lf 123710025212065)) (node (lf 16980549869) (lf 8781713109969049321492) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764852231) (lf 3408153) (lf 8707854082677108604960) (lf 4764852231)) (node (lf 15302295720) (lf 1144021520621748288) (lf 15302295720) (lf 15302295720)) (node (lf 5436383241) (lf 1112516660839645198) (lf 5436383241) (lf 5436383241)) (node (lf 1117020816129425576) (lf 8707655913298387664908) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1812111379) (lf 3260753) (lf 8781695121958818873412) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 102264245534764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 13289021510) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419347177) (lf 8707583856803861233678) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 8781695135152958406748) (lf 6789122479188201341064)) (node (lf 3825639449) (lf 1080969474154692636) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218701) (lf 6493893499862860808200) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872528070710259515448) (lf 8191075026037589147668) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52228882915343) (lf 1008913529518686238) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9298276029010826690656) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971973) (lf 1044909887320621064) (lf 59930430971973) (lf 59930430971973)) (node (lf 140204578824415) (lf 8191237158922709663770) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 92919001325703) (lf 3375401) (lf 8117459201921619902512) (lf 92919001325703)) (node (lf 10920940896786848227366) (lf 1144031966183538774) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794243) (lf 891811142845382682) (lf 1794243) (lf 1794243)) (node (lf 1925347) (lf 8560181039900245147660) (lf 1925347) (lf 1925347))) (node (node (lf 83418980732527781374738436) (lf 3162463) (lf 8560280150977884684358) (lf 83418980732527781374738436)) (node (lf 106114751733905) (lf 1008911879311720512) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976631495) (lf 120952453726259) (lf 122609976631495) (lf 122609976631495)) (node (lf 111830139851395718072385586) (lf 8707745986390446866446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 117660831580246) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622825) (lf 131952669982760) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451359) (lf 8191020976244990836744) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523833403) (lf 8560172037099036901396) (lf 8523833403) (lf 8523833403))) (node (node (lf 7010483411371519295630) (lf 1116999921246863400) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575585) (lf 666607519627640840) (lf 12953575585) (lf 12953575585)) (node (lf 134705812644037) (lf 8781650052977196253192) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590849) (lf 1153006175592775706) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 112160656195725) (lf 3408183) (lf 8781641067768174051376) (lf 112160656195725)) (node (lf 128105521225897) (lf 1135033563021803622) (lf 128105521225897) (lf 128105521225897)) (node (lf 6375989319) (lf 1112496871911751728) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399416036) (lf 8191345237617185357836) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 954862087519248530) (lf 3195245) (lf 999920069864292432) (lf 954862087519248530)) (node (lf 1482805) (lf 1117015862554853472) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 15838576691) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 878297595049787416) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845856923) (lf 1135023662652096556) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918370892693662) (lf 7231844327605877866504) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14020102025499227553884) (lf 1071938082557263892) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10625612834976808796184) (lf 1026927929101942830) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1597507) (lf 9127780360) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 6493920523659648335884) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224686273) (lf 7231916398394055458848) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 990879885126402080) (lf 1597587)) (node (lf 123705863905425) (lf 131954483085370) (lf 123705863905425) (lf 123705863905425)) (node (lf 1035945575865442498) (lf 1112519959240359948) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404901) (lf 6493974566855176880140) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 97316511015049) (lf 3260741) (lf 122058944790596) (lf 97316511015049)) (node (lf 16040468655) (lf 1116978479159509020) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1112511166905303108) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452463) (lf 7231817309306648477710) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759285257) (lf 3506553) (lf 140752387571806) (lf 31337759285257)) (node (lf 1466535) (lf 1144046256949018648) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 7231754255613330292744) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 84672327663636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572181645) (lf 1008913529384468508) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095008) (lf 9445615746041636225032) (lf 123709958095008) (lf 123709958095008)) (node (lf 2089087) (lf 8117288053041151606810) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3195163) (lf 8707863089876363362336) (lf 13355786375)) (node (lf 6912548903) (lf 1026937276360065108) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 891794094777851924) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 882782498147827724) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3424597) (lf 999907975236288582) (lf 10403094675)) (node (lf 35737416622121) (lf 125353990062124) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 1112510067527876678) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731837160) (lf 792711605111881742) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 828750302635278472) (lf 123158389325835) (lf 9445795937305731367006) (lf 828750302635278472)) (node (lf 8120705081) (lf 1080987066340999196) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 8190993954647226564616) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141303956185273) (lf 7305703368091958116372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615247) (lf 1135014319085289502) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 9150621013826612281444) (lf 17114325167) (lf 17114325167)) (node (lf 13134568226422340206660) (lf 120955406614536) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9445881521099734106302) (lf 9445615755937240875034) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 92368641532038) (lf 3440943) (lf 999895880608383024) (lf 92368641532038)) (node (lf 11342766217) (lf 131956428505155) (lf 11342766217) (lf 11342766217)) (node (lf 14832738501) (lf 12013748250) (lf 14832738501) (lf 14832738501)) (node (lf 59930565189677) (lf 9395896332) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 83418980840616371656237060) (lf 3375457) (lf 8781650087062056714310) (lf 83418980840616371656237060)) (node (lf 864788446912512144) (lf 1144019868133081152) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1108007568553951430) (lf 122057803939920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 108861181181966) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 125357412974692) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814629402) (lf 9150611973642008690728) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 5903651732698609958920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 891794095449096212) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843072142) (lf 107215269134380) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197744801) (lf 882780298319126536) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443613413) (lf 9445777875628221857800) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002353) (lf 129752707727386) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1171471) (lf 3522871) (lf 891820483728162884) (lf 1171471)) (node (lf 1523886) (lf 139654084452478) (lf 1523886) (lf 1523886)) (node (lf 6375989263) (lf 16577331248) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063399366860) (lf 9445723834631716569100) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5838675991) (lf 3211631) (lf 1153042459476590672) (lf 5838675991)) (node (lf 1515701) (lf 1117018061578109028) (lf 1515701) (lf 1515701)) (node (lf 14967087323) (lf 15973376110) (lf 14967087323) (lf 14967087323)) (node (lf 8121131061) (lf 8191345238716696985614) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223397517) (lf 1008913529116033048) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550840477) (lf 131956831207468) (lf 12550840477) (lf 12550840477)) (node (lf 70925010329693) (lf 8191075019440519381000) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 127553281785876) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10625756967207516209176) (lf 1135014320159031342) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 811075) (lf 1112511162878771208) (lf 811075) (lf 811075)) (node (lf 131407143297191) (lf 81373255860236) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303419248833) (lf 8117360113933724549152) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 4630585349) (lf 3293455) (lf 1153009474127659040) (lf 4630585349)) (node (lf 8265006124671624773784) (lf 963877535526600768) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486466157489704943750) (lf 882803942785318926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 8191075021639542636556) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97317584773261) (lf 3490121) (lf 140750642741316) (lf 97317584773261)) (node (lf 131403519221903) (lf 1008893187614048286) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995624981) (lf 1071964475467087940) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372026984762365821102) (lf 8117261024846317568014) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345598984) (lf 3375485) (lf 130857722298476) (lf 10330428900450345598984)) (node (lf 2023615) (lf 7822176177757792567324) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 8117197971152999383048) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974935) (lf 8781343814799604269076) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 131954482839580) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1080987070099095636) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747966) (lf 8191147086930162090010) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 882802289357127728) (lf 13355901063)) (node (lf 11745419399) (lf 1135023667417153620) (lf 11745419399) (lf 11745419399)) (node (lf 12175328519692063621130) (lf 81371847065620) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8255299691) (lf 8560172032700990390284) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161240211) (lf 3424599) (lf 1153030364848586822) (lf 14161240211)) (node (lf 1369129474381430824) (lf 139647641436204) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653364884) (lf 1044943973187911750) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153054011731804336) (lf 8707655914397899292686) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 50031738740763) (lf 107213659177000) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 1144046257217454108) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 5682263782215928414216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1121531563521933496) (lf 8191147083631627206676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326807) (lf 878304193193394216) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862583857) (lf 1135043461646352504) (lf 70922862583857) (lf 70922862583857)) (node (lf 128108474425541) (lf 130851011411976) (lf 128108474425541) (lf 128108474425541)) (node (lf 2105473) (lf 8191246166121964421146) (lf 2105473) (lf 2105473)))) (node (node (node (lf 122891) (lf 3326257) (lf 122057602613296) (lf 122891)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738445) (lf 1112519960179884058) (lf 14832738445) (lf 14832738445)) (node (lf 1639370194860933164) (lf 1071933684510752780) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117110136283283) (lf 3391845) (lf 8781713137456840015942) (lf 117110136283283)) (node (lf 1080969475564830864) (lf 1135023663994601556) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798001593970114710) (lf 14764703795) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 8781541969884674048014) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 16107724944) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564859) (lf 131953072652332) (lf 1564859) (lf 1564859)) (node (lf 140202833862815) (lf 693629114774667272) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 8707754996888236507156) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749213) (lf 16107724844) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953460897) (lf 891811141637423112) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 7305550241306580729868) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 8707854079378573721626) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 96216999387271) (lf 3506491) (lf 8560181070686570725444) (lf 96216999387271)) (node (lf 15704998062) (lf 83572547747864) (lf 15704998062) (lf 15704998062)) (node (lf 13893165199) (lf 891820486345408580) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538450182222) (lf 8707908114877520871436) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893319) (lf 3482023) (lf 1153043558988234832) (lf 10268893319)) (node (lf 2007221) (lf 139654084034686) (lf 2007221) (lf 2007221)) (node (lf 14967070931) (lf 1112516666074136668) (lf 14967070931) (lf 14967070931)) (node (lf 7852564533) (lf 8560289127390813863950) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537361557) (lf 131954482806808) (lf 10537361557) (lf 10537361557)) (node (lf 16980123829) (lf 1135043453861691436) (lf 16980123829) (lf 16980123829)) (node (lf 70925010329633) (lf 792708306576998408) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980599005) (lf 8191345242015231868948) (lf 16980599005) (lf 16980599005))) (node (node (lf 106113677910169) (lf 954870335466537012) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 1071955126732570632) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 9445399575458545303564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506746634698944) (lf 7305793446681575456800) (lf 9482770506746634698944) (lf 9482770506746634698944)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 8560172043696106668064) (lf 548869)) (node (lf 88521223381137) (lf 1116999922052169780) (lf 88521223381137) (lf 88521223381137)) (node (lf 125358017388738) (lf 891789700019830796) (lf 125358017388738) (lf 125358017388738)) (node (lf 8121032807) (lf 693631313797922828) (lf 8121032807) (lf 8121032807))) (node (node (lf 927837190414786694) (lf 3440961) (lf 990899676335702084) (lf 927837190414786694)) (node (lf 61027123601455) (lf 756690508969213980) (lf 61027123601455) (lf 61027123601455)) (node (lf 184724396580942) (lf 13153894451) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735787) (lf 7231790287708884205582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429708439) (lf 3539315) (lf 127558113624156) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 1080950782188306456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 1153043558988439646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114357) (lf 9445777878926756741134) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521223348365) (lf 878294296783290396) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671697354908) (lf 8412580087702768582708) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 12987084341976450695200) (lf 7305793433487435923464) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050861) (lf 8707863083279293595668) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 130852622024736) (lf 1006706695)) (node (lf 1474728) (lf 131954483134528) (lf 1474728) (lf 1474728)) (node (lf 5436399625) (lf 98415820800014) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803241) (lf 96766418878476) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 792721505079378056) (lf 3342667) (lf 8781650085962545086532) (lf 792721505079378056)) (node (lf 16040452239) (lf 1144001176435408926) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509879316) (lf 108859637760070) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107185) (lf 720654011073822734) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715631349909) (lf 3539325) (lf 8781650099156684619868) (lf 101715631349909)) (node (lf 1515577) (lf 1134992876326191132) (lf 1515577) (lf 1515577)) (node (lf 123709890928845) (lf 9445363544462503018504) (lf 123709890928845) (lf 123709890928845)) (node (lf 2039929) (lf 720657309608706068) (lf 2039929) (lf 2039929))) (node (node (lf 34636831121423) (lf 878307491057238046) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575599) (lf 1117024664016584800) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 9127460872) (lf 1876069) (lf 1876069)) (node (lf 141304358887647) (lf 882790194729222170) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740061028098481635332) (lf 3211553) (lf 8781532981377116962864) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 131955758227542) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695939) (lf 882803943590625306) (lf 1695939) (lf 1695939)) (node (lf 16040943843) (lf 108861046964236) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801155093) (lf 3244381) (lf 130855172161606) (lf 46732801155093)) (node (lf 106114751783057) (lf 131953878761530) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248672278) (lf 1466448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007699) (lf 8117450176030667472910) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 105562780491840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 1080987066475216926) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 666607517010395144) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615707) (lf 107762072190996) (lf 8389615707) (lf 8389615707))) (node (node (lf 122608365592731) (lf 1026927928699289640) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806492703664705568800) (lf 1112467182413004808) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134706081112293) (lf 8781641045777941495816) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808577) (lf 1044919782925271066) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1206988891270258698) (lf 3506485) (lf 8191345257408394657840) (lf 1206988891270258698)) (node (lf 15637881001) (lf 1144039662764933220) (lf 15637881001) (lf 15637881001)) (node (lf 6376005711) (lf 135800424103968) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 129751768203276) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733705035423890) (lf 3457383) (lf 15838576720) (lf 810733705035423890)) (node (lf 1482931) (lf 1026943870007279712) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 15570722920) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 1152999578523009038) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 878288798956634136) (lf 18143888187405) (lf 18143888187405)) (node (lf 16845856923) (lf 1144019866924613676) (lf 16845856923) (lf 16845856923)) (node (lf 8265145767599913156766) (lf 8707556831907562078216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727329366109) (lf 999880487445594132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53328528777241) (lf 878307492130979886) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695649) (lf 135798813491208) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777123) (lf 8781289767206029213708) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 8781695098869074690074) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 108862389141536) (lf 548883)) (node (lf 123705863938193) (lf 954870335869190202) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912925767) (lf 16577036300) (lf 6912925767) (lf 6912925767)) (node (lf 66527500738601) (lf 8559982881516640485388) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 88520417992845) (lf 3178821) (lf 1071964470836330564) (lf 88520417992845)) (node (lf 11879702695) (lf 1008892088102420508) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 990899682174271556) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 8707529813608332689422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619768341) (lf 3424633) (lf 127558247841886) (lf 18143619768341)) (node (lf 1515671) (lf 1080969473886257176) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 5682227753418909384712) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 7231817312605183361044) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682637) (lf 878307490923020316) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1080987068756918336) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 8191237149027105013768) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980549853) (lf 7231844337501482516506) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 8781641058972081029152) (lf 9597689991)) (node (lf 1867956) (lf 963886881576763476) (lf 1867956) (lf 1867956)) (node (lf 7046995977) (lf 1112477078823108628) (lf 7046995977) (lf 7046995977)) (node (lf 1117024664621465768) (lf 8781442889593360089100) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5570207763) (lf 3293521) (lf 9445777908613570691140) (lf 5570207763)) (node (lf 1450033) (lf 116557896908844) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 13288529990) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 8781370833098833657870) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 720660063086346376) (lf 3441023) (lf 8781713149551467921500) (lf 720660063086346376)) (node (lf 8120639541) (lf 1080980469271134236) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 7231763262812585050120) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872496543863466164280) (lf 8707583860102396117012) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86441664369572614550798358) (lf 1026927928028200990) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 9372063005305799114848) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 1062924286098538504) (lf 64328745918533) (lf 64328745918533)) (node (lf 140204578693311) (lf 8560172040397571784730) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 92919001391241) (lf 3408169) (lf 8781541988576371720240) (lf 92919001391241)) (node (lf 10920940896786378440712) (lf 1026943873429831776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925315) (lf 98416626106394) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 8707754992490189996044) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840616371656237074) (lf 3277151) (lf 8781641079862801956934) (lf 83418980840616371656237074)) (node (lf 132504104607913) (lf 131954281414720) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631447) (lf 120958292295760) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 8781532962685419290638) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759250) (lf 123154966773771) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 1080987067146305576) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 8559955857719852957704) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 8707745989688981749780) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191075032088930599054) (lf 1135014319756378152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17248559295) (lf 720650710592782344) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 9445732839631948070920) (lf 16443580645) (lf 16443580645)) (node (lf 70926889394241) (lf 120956614574106) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13691388045) (lf 3424567) (lf 8560289146082511536176) (lf 13691388045)) (node (lf 128104984289417) (lf 1144040762276560998) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731143) (lf 11811577904) (lf 7449731143) (lf 7449731143)) (node (lf 1080994218402152652) (lf 8560280119092047478796) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 954862087519273109) (lf 3309933) (lf 1044956066809086032) (lf 954862087519273109)) (node (lf 1387139475112869908) (lf 1135030261064368224) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107586587) (lf 15839158380) (lf 6107586587) (lf 6107586587)) (node (lf 8389599349) (lf 129751902421006) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478164982626875818004) (lf 878300893584719896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953542837) (lf 131955757334572) (lf 12953542837) (lf 12953542837)) (node (lf 9371950412022486253726) (lf 720650712538939400) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020088513050675347548) (lf 1153002877057892372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10625756950164884652056) (lf 1035935128356700206) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 565315) (lf 16577003528) (lf 565315) (lf 565315)) (node (lf 128108608413863) (lf 7231790286609372577804) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956250849) (lf 7305703374689027883040) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 13020315782) (lf 3162383) (lf 999887084515360800) (lf 13020315782)) (node (lf 123708011454617) (lf 1116999922454822970) (lf 123708011454617) (lf 123708011454617)) (node (lf 963883583311200390) (lf 1112473779885522958) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835916005) (lf 7231844329804901122060) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 97317584773263) (lf 3342661) (lf 127556503011396) (lf 97317584773263)) (node (lf 131403519221927) (lf 1134992877669023772) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 1044942877702815812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762366017742) (lf 7305604285601620901902) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84626873552489231146975240) (lf 3539321) (lf 129757942218856) (lf 84626873552489231146975240)) (node (lf 1466519) (lf 7822131141761518780444) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 7305541231908302716936) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 991351) (lf 8117261028144852451348) (lf 991351) (lf 991351))) (node (node (lf 14832345237) (lf 1026927927893983260) (lf 14832345237) (lf 14832345237)) (node (lf 8523358271) (lf 1117024661869101120) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564941984) (lf 891787498379329544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023726687) (lf 7231916395095520575514) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10134610055) (lf 3244315) (lf 8781650066171335786528) (lf 10134610055)) (node (lf 6912598055) (lf 1035944475614822484) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 891794098066341908) (lf 876623) (lf 876623)) (node (lf 7315742819) (lf 107761535320076) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161191059) (lf 3490133) (lf 1044943972181082182) (lf 14161191059)) (node (lf 35737416605737) (lf 16107307052) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 999907980940656710) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 96766553096206) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 828750302635262088) (lf 107212585435160) (lf 9445804944504986124382) (lf 828750302635262088)) (node (lf 3825541145) (lf 9371954881531346681884) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 8559928836122088685576) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284712) (lf 792714903646765076) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014166282395) (lf 1144021518340046878) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 1117024664285020260) (lf 17114325151) (lf 17114325151)) (node (lf 13134604255219359170628) (lf 122054918258696) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9445881521099733975230) (lf 891797393983979546) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92369178402950) (lf 3178801) (lf 1044931877553176624) (lf 92369178402950)) (node (lf 15637749927) (lf 131956429316192) (lf 15637749927) (lf 15637749927)) (node (lf 15906480325) (lf 16577151002) (lf 15906480325) (lf 15906480325)) (node (lf 68726792478765) (lf 990868890010124300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190675) (lf 3490145) (lf 9445732873716808532038) (lf 99516071190675)) (node (lf 1080969475564880040) (lf 1008922874427998292) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553951382) (lf 135804584968272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 8117459183229922230286) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 126456924602470) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414197357364863026) (lf 1080990365681238056) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 105785658228184424395685918) (lf 6493947543058389352456) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816747) (lf 108861583835156) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 116561319460908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526449) (lf 882803942382665736) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 9445795890026731372552) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002337) (lf 130852219371546) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9961593097067773902854) (lf 3359035) (lf 108864805060676) (lf 9961593097067773902854)) (node (lf 1917102) (lf 1135043458626453624) (lf 1917102) (lf 1917102)) (node (lf 7449731087) (lf 1112516663121346608) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 8707863078881247084556) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 3285391) (lf 1044957166320730192) (lf 5838725143)) (node (lf 12416622741) (lf 1135032460087623780) (lf 12416622741) (lf 12416622741)) (node (lf 14832853203) (lf 17181335680) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 8560280120191559106574) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805813403) (lf 1026927927625547800) (lf 10805813403) (lf 10805813403)) (node (lf 16980074677) (lf 136355548954668) (lf 16980074677) (lf 16980074677)) (node (lf 53332690051105) (lf 8560009900915381501960) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050875) (lf 129752305074196) (lf 17249050875) (lf 17249050875))) (node (node (lf 88521357631633) (lf 1144021519413788718) (lf 88521357631633) (lf 88521357631633)) (node (lf 1614019) (lf 1044933528968298504) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394310) (lf 8117234002149041668108) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171700960) (lf 8191147090228696973344) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1409392645) (lf 3326223) (lf 120957017227296) (lf 1409392645)) (node (lf 8265006124671624773776) (lf 1008913531800387648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436399685) (lf 882783600276701198) (lf 5436399685) (lf 5436399685)) (node (lf 136904835915945) (lf 8707583855704349605900) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 97317584773257) (lf 3162443) (lf 8191345268403510935620) (lf 97317584773257)) (node (lf 11745419407) (lf 1026907586123563038) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045637) (lf 1112519962998456388) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372026984762097385646) (lf 8559982882616152113166) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520954929301) (lf 3391869) (lf 140753327095916) (lf 88520954929301)) (node (lf 1368215) (lf 1080956280014962716) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 8190984947447971807240) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2040055) (lf 9445426601454356086804) (lf 2040055) (lf 2040055))) (node (node (lf 18144022454287) (lf 1116999920441557020) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 1135039061720793172) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 8560181037701221892104) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634616894) (lf 8560081968405024210970) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 107763951239216) (lf 13356032135)) (node (lf 15503581351) (lf 1144030866671910996) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 9932529684) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 8707745985290935238668) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 120959567364166) (lf 7748434236364146507923)) (node (lf 1369129474381414440) (lf 131953476108340) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098995421161226388) (lf 1112516664597741638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153054011597586608) (lf 8781442890692871716878) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 85231410240267290920763402) (lf 13087408172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 9372062967922403770396) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186360) (lf 8707655917696434176020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014166282383) (lf 878307491728326696) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862534689) (lf 1144050660901109880) (lf 70922862534689) (lf 70922862534689)) (node (lf 15638241507) (lf 140746616209416) (lf 15638241507) (lf 15638241507)) (node (lf 70927023841401) (lf 8560181047596826542106) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 221195) (lf 3375413) (lf 127555160834096) (lf 221195)) (node (lf 12416589993) (lf 1035953271707844708) (lf 12416589993) (lf 12416589993)) (node (lf 15906480269) (lf 882803943993278496) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399517228) (lf 1152998479011381260) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516339658901) (lf 3457381) (lf 9445795924111591833670) (lf 99516339658901)) (node (lf 1466419) (lf 1144030863249358932) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 14765416540) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 9530114062) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521691) (lf 136352529252472) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 131953475354668) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612375) (lf 84671522357256) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 8781541973183208931348) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749209) (lf 136352529055788) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559281) (lf 891787500996575240) (lf 17248559281) (lf 17248559281)) (node (lf 61029942616163) (lf 639588118269378572) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304358969537) (lf 8781641055673546145818) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 96217938927759) (lf 3522875) (lf 8707755023276515573828) (lf 96217938927759)) (node (lf 59926672416781) (lf 954846693550620696) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 1112497972765573188) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182190) (lf 8781695091172493295628) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14429659287) (lf 3359091) (lf 1062977062656868432) (lf 14429659287)) (node (lf 16443154581) (lf 1135043455203901560) (lf 16443154581) (lf 16443154581)) (node (lf 16846151899) (lf 1112518865097424988) (lf 16846151899) (lf 16846151899)) (node (lf 7852433461) (lf 8781650056275731136526) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230805) (lf 1116999920173121560) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123805) (lf 1144050653250650156) (lf 16980123805) (lf 16980123805)) (node (lf 70925010313297) (lf 96766150443016) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719085) (lf 8560280123490093989908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863954585) (lf 1008913530995081268) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 1112519958971924488) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 5903651734897633214476) (lf 1908841) (lf 1908841)) (node (lf 9482770504547611443392) (lf 882793493264105504) (lf 9482770504547611443392) (lf 9482770504547611443392)))))))
set_option maxRecDepth 524288 in
private def p40931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1615d81f10502067404552c3916642ec23990b4916711a423390d4905b20b4459528983724a22960c4ff0c92114a95fc01508a54af61a9827aa57714040a952738b1e49ca95cc7b10ad54ade095826500b14ad63d3869ca37311548dc52b387fa1baa958c28125294abe27a92a2a55b0434023521f86a609f221cc439086a487a955c12500a54aa62808156902b220440a52a7854e4a32424c8f71091231648d88c4a54b192c34e52a38c96114a950c4f50ad54a7e044929d811600bc054529989ea1e9c94c529b89ea4a662c5856aa52f0a9c94ac64b04ed4a4e017808d01094a461fb84590ba2101a947c02f01260212946c64b04f94a2e05a92898a020542943c01900c94a1621b926aa5071c94390856ea503110c21f927f8e4a1c842b2527d862a1b9c2fc527b84ca015a14ec29d010d496e0e0925aa4f30d8c0a9527782ba4914056921a907323dc41c52758b024002939c7a70ad51dde3bb87830dd549c601a8418a4df0d943af526d888a10fc35485eb0d2d0a5614a8276a4d7499403243d587aa0f9c19252698882499e1758016a4cb456432f436b86d61d7a931d1050b024082930c12b00a5497e23390c0a32f00641249196a4bb17ac20c525b854e022a92cc10d03d6015c12282bea4af200434787faa4ab0a9c043485b91a2216a929c7a70fed49460e08566a49f107c864524d88be01ca925c3f9229e106420d8479002e124c26b524984e204a402b524788aa12cc202518588b64612922c05b003e059c031524380aa014c1a58130a48306ec0df832491df007c03491590cb915b646888ee8ad315b42248568a47f040c26b51db8e420ec48ed47b78e421eda91ec34d04e548ee187830b03ad48e62c68538914f229c21e51f7902a220445848099212202239fc71f0e7d24a68fb8928a46f206491ac91b11d945de38f9176a4670d3c8bb52318c4e4892917c3ab0fc60faa1acc2e302760d62916c15f24570b8c1ac5229861e0c2c0e65227925624a2912c71f069a1ce2911c4ed035a0502910c31b07d5487e0568140a43b485403248919236224290dc1412433457440552178916136290ac8151102225a445c88b111a249a431c91110c5484e06382f290ef24ac43b521182ca3c3a907c61d241535560b28d54a41b0cfc139520b847617ea904c8850785481e2dd86eaa40b031c7a6520383a60bca8ecc71f069a476247fc8ff05e5480638f86250e7147fe38f91d890830b8c1cd813b0e2e0cec0798840a3fb1c24332879285e31c5c19782f0a3530ed434d48b98c4608ba434c7170de6454c39791f7117121060d7830723522102402c80510d10bce17082f2a3f71c843a787b2a3f324844594f8f82c63e3a8f8d1f1023547de495890aa3df0ce438b91ee90a323f442851f58192144409d8f16910f221c487c911121d47ce08e91f1900624528f7c2510e5e214447e8912a3db0ce438b82e10dea0bc639782f103a7218448641cf839e0c6c0e94dff82c637fa8f5c1ef101a246c42351e9900a222a8f3c1611cd920be488882e91cf23f447351e58e3e1c0c8ef830d0e71478e38f870706861ce247fd1e1023120b6490882c900f201c47f86cca3c3218441651df8b3e17ea8eec88510c3248443051db8eb61eda435c80710d60c1a471c92b11c5476638087389e1705ac78551d78e9e1baa8eac88307853cae20f8bdc906305940ae8f2a9007200c41851d385d21c843ad86eaa3a30e648e7c74906ad473649588b8a3971d3c3da51c99a32345420f8d16a38f191413b51c5819a2254413c8f7104d470e24584bea38313ec0a851bf8e4a03fc24584d6a37b1c7c38191a2a2db1c7c8de43c987260f24183916d1105467638f919c826f1b4437184bc825f04dc187812ea37b0d34382873ca3772e5c5de87c3177d46e60c584b30a6946de0dc91b5816a05428d9c70f0bb546c63f283ab0f6d46be1a5827287cb061c03643d387ca0f4c19251ad88be01ba449c9091125132e38e84caa35711740ca806c90ab0d2439f428d851a0c1c42a91a9922221ba20cc3f90831157e38f855e8d0f1164037455f869a1cfa261c7250d0e114c248855f0eb2135c18d87b6897712ec36a84c2a34f1b4437184b8a34b03fc09a51a3869a1cf28d0c0e3097d467e1a7873ea33b0d3c39e519b847e167c2fc51998e061cda8cbc065232b0ae442cc80d123621628c9c085010e0154029810707660d2c8a7519182b214ea8c7c2950d3546362d6865ca31720448c4c8f71191461e24686eaa30b191422951838c7e114a8c0c12501cd45fe27e86eaa2fb0d7c0db814ea2f70a2403c51798a02114a032c05b00c945de380873a80f3017403c51758526021a8b9c26f00a945c61a383ea9133246444c516f860e217c8b6c92b10d545ae21190c8a2d3098402a5167822207ba8b2c02d00f1458e1348054a2a30edc3a79150a2c3202c40bc919102d457e0918324a2bb2464419515b906a246c40c515991de234440951578a1e1be43b548d791b2235a8aac39106af0b8c1ab51538912131a8a8c7210aba1f5c3db514f8e4608ec192514d8906022a8a5c459080d45261a580ff09b209b40998479006a10628a3c347042604d28a2c7210d2a450e11f85fc970f0cbc19a8b86a28308ec2fc513f865244f617082f084db03fc26b425b84da096c19245e38b3a178a394c7170e51) (q (ReplayFast.packedGroup 6 0x1429d6c03500a54e16354891f0f4e4e129d5c7a70ac94ea6056816302814e9e19293a58202041400b53a3902e01da9d0c839103601da9cfc0ad02814e763b286608ca7194c28e483390664da29cdc5eb082945e623f9178a7330a0403c539788a2247a9cac7650cbd4e4e8df8416a723230c28c538f813a1a1a9c6d32500a14e2e22c806ca7131e7c451892ea70f009c8bd538588a21a5a9c1c16500cd4e060b991b4a6ff185c40042db813e09bc16d537d878e21e4442537b8d4215a4208c5dd098a10429bcc47d00760a04045537789ce050a9bac4af0dd54dce43f8932a6e305b400f8068a6df17c42d252fd82e64bf29b6c5c50bb21baa9b5c501123d4da62508402a6cf1e9c3fe5365824609629b1c8d10d014d8601a8054a6bb4574273935d02814d7e8ae84e7028a4d760078872a6b7139c9acc0ad02894d5e3ca867ca6ab4c6c8b243e387a20f8a9a9c01900c54d4622a84b308154d3e325934d88f64d2e2f5869a925713b44955349851e0c929a3c02700ed4d1613f9286824f047c0938324a68711ec20b53418b7e179e2f385a4a67f009c03c533988fa00ec92a531391161daa981c47d0076022a97ec0b501d14b2627b84f90b8a1baa121c5ed04854b0e03292b9800201e2598c54716614a961348056a5330a248b25277835a2444939c00b00ed497631a82890d0509ae01d88b484b309641358324a44711f401d8084a437009c405881700f1468601a83f9002d464e149808a8d1b00bc8c944c38d1a130a8a9c05f24ed23be02d88eea293122c8a4492b803e486a420c1db10810bc637a82f09243120c97e491f88fe49ca48dc4832591246623f92b89223017c911483182c220c2483c7132341178e38d85e28bcb1c6c2f2440387de100a1aac2e306a9131e38e84c6920b1c748a9472d8e2e1cb2398c7170e611cae38b872a8e5f1c5c39744c98e3a13223cfc7190f3d1e7638c879c88230fc4208435b85c60d6a0a3c05f028d04fe02f813e828b017c0a2414380be050a0a0c05f028101ee02e807a85df0b84177407780ba01da031c05b00c5019e02d806680d3016c034490391664b0a47ec4832549236624093029167119445948b588f64972446c47f253121fe446887e90a7223442948a39222228a437c91110dd220648888b49077220441d4829910220a240fc881103d228648d88a089e7236427948bf91b222fa45bc8d9116d227646c889c907b236441e48df91fa237a480c921120123ce490891e91bb248446e4879924221e241fc92b107d21ce48c8872919b246447948c192322332366c9070d99229648286cc9147240c36644f3918213ca21ec8a308792286450843c913f229421e4873913e10f2183c873060d21c6438830690df21bc183486d90da0c1a8b2c47100ba4592919c71f2465482e391920aa41f1c8c907523f892648fa8e5c721239548061a69200a3cb185c8f251df8e46477a8d8c7212361467e38f919ea3331c7c8cc48558e3e21528d1c71f2345466e391919a883b0fe420e441587f210523d9c7210f651eee39087ba8f6b1c843da449787f6125a39ec71f0e791ce638f87388e6f1c7c39b440587ee10123dcc7210f7102fe17580be8e771c7c39d45fb8e4617ea8a1c723228517f639185fc8bef1c8c2fb513f8dfa44fa8a0c723228117e639185f888370fe420d441787f2105a2d2c3fd0b49102e1fb840a88130fdc204426d8e4a09b226ac72509a9137639284dc89af1c9426b44db8e4a136a93ec3f72671491e24193128dbf1b7c93e51bd87ee491a8bac6252379452e1fb914a91ef025c01d847d22e9233e47b88cea437016c0b080ad243601a299ec2f701cd4cee131822aa673115425885d908154cde23d8452a62313e49885335848a4cce2d3822aa6630db437548f9887e112429a48d191a223e2997c5bd0b9a1baa996c455080d4cae3cb8682a4a3120427a858d24a10a76241829c87c70f8c99253298eaa09ea992c03126494c9e130822aa63f026498f532580660c92991c6350d054c8623f84f50b1a159a98fc45d031e01b298ec17923814c6e1408276a63309bc02c53178c960a5298ac26706494c4e01c82a9010d4c4627b86eaa5874b0c236846f21f54c3e138832490eb0c1c4468874906b246c41a530d8c9a09f2985c6310c5e167c2fe53098e662002981c501038a4c0a406c91b10194c1e1fd8452880f0fdc2035305943e28b43e28a289193232447b8894a6070544980c01101091d663ac87b690b30064124806510b20afa97fc2a306494bf63d482ab0d394bee153914ca5f30ecc1d7928c959b2b5456687c515a14bde2c1851a89b31c9426c52f58dd64b2c1fe8452a5e7193c375485d91022172978c48b0dd5240648086cc9087236442152ef8502067494f52eda5b61baa975c0fb24854ba628c92e7918a22aa945c1c5251523b6476891b11554b9614082baa5bb115496e48239236208a971d0c108ea3b5296ec3f725ba14ca970c4b109564b2a96fc3b70f6d4b7625884ab25992426069882592122092419c8331232223a45ec91111794b6e1fe864d08a54b6632792d4a5af0ff400b52d58c9a1baa969c83312322112968c02f011a021a952c2a7254948e627a9238a59f00bc04680549097220442552cda596114a90bc725242d4b2e32486470dd54b260e09272a58f0f5419287351001) (ReplayFast.packedGroup 6 0x109c6dc555faabe55842148da6aac342c4aafc42508623662aaed41f1223456c488555b8856109483b5559998e32b420f8c8896a72d4c5ad8611176d2d4e309860d16a5555e9928056aaab1264aa855538c6a11a443953a3804e4e8c40555518cba169c204554f833a13142ab554d84fe197aaa5c16d2a6255268c585188a7b138423388a08a6f14dc221853ca9070a24a41554782ba09fc0335537901a205ca9b8062820b041407d8052aa8b0084a6955438f2e1552aa0c81511f549969328068a753139c9d4553f8c8a09eaa9ec8c90a3954ee41d88caaa7347dc243533d82524cf2a9bc00100ed54d6222953386c609eaa98c01f02da018aa97c1652a5b0084031543f87de0084250816d00c6202c407881110e6224c8c4865308052086088815b015a0334410881722ba50faa95c0b52a530d8c0aa552788be51d2a92c48325a1548e113822b0c42478aa90c7b90f660c2c368873a8ceb1bc4394466d8cda111433a551f883e108c6d3551d8d16546e11f85f8a3df011430991eeaa3315648d886e304d9545e07981e102391d463a8875308a554561d0879caa2718042f14089855606fc0445511806a22d2a87c3f708aa114aa86d17522da1022a85c7ff0ffa1c048d155098e9e1f5c3c955078dea1cbaa82c03b08fa021aa81c7d5076a1a3c8e555018f8653fe1cb83c6a9fb1b4436a855909ae0c6c3db54fb8d121ee2a7cc395078d53de07994f5818e0462a79c39529e31f3419a872d110e0f1aa77c63f0ce153b63a787b6a9d701740d684ed26c601daa74c4f508fe114aa73c5d1267553961db87baa9c718cc3b08670a9132144432484fa91246d2365c24d109e16ca263c6cb098d5386228866ea9bf05e427d8534a9bb0a048b2484f91ba213aa6dc4510a694eae2c593aaa9b306540395375896e4dd2a6bc50102f646d2a6ac01929a705ac03153ab88fe4eaa8dbc173236d53462e5933aa81319d433787512811533e24081c1010953363c285910a72114433554cb903e22c2a64c19f00ed531e8fb8062a98b456403254c389ce2282a60c01f00c9215e40b8856a97f0fe42cf80170836106423c923ea4f704a493d54bd88ea06a403d549d87f25272a5dc5ef064952e623c8418a96f205ca5154b58022015aa59c50103a952c604d806aa95f18fc34e5363903e229a44fd363113d52b62d387610ce552ae8d780eaa953072404254a7888a09daa42c4ff2909529627f84fd0b81528e016847100ed528643b8356a93f154c2628416a93b11ec966549b851201eaa4cc44f04f51a3623e803508321a3420b517b88ee45eaa4bc45d030601b2a4ac32f0e55524e29c85350e161d443755491815a5142a47c75b07621ed2a46c19d268d522e27d81d529130ebc0aa4ae995c2103c5745487891612f2a3ec45928f917062e085d30dd552163278452a907067c23b807b29031a04468881ca87f009ca1f52eba5d6014aa3fc18300e551f6048806ea8f7116403954798ba208b2a3bc45928eb026c037547388b619baa38c1cb253d51be08384daa8db18d432e530f84ba4c3aa35c4e728a215dc8ae9390a8d313d48c2546788e621ca414c829119551962008a20a8c702ac116946185da032aa2fc4ad281551760ce8353027d4bfe14f92fea8b707240e58324812b00bc04a9168a8b3124c26c53b98aee4ee20bfc17f016a0552267c4cf092d515e05b9455899a125aa29c87f0d9951460d184ed0281513ea058452a897014ca258056a5a74b4c0f7544d89ce067c9d08140a89709bc052544982524c92a23c86b109a09429f8c3f927e15116a1d81ef1092206aa21c05300ae09840525441807e0c92a1dc475287550fe0cf843900ed50f605680cca87706a403b5439805a11c40cf815d286f01dc8b080628f17116c3c584b50a7550d631f9178a8670d0409a54318c9645e2a17c27704f608e4a16c3ad055950ae2ba8516a85348549b45427904e204241bc825106d4fd638393f4a84b115c2e48406a84750348b25319813e4c62a10c28f04ed507e23a81ad00f5507605a8016a837039c38980e8a833123c25e541790d620ac08e54158382120494754138126120c9239241251d5046049802f24ab120c92a540f8b2214e2a06c819101a0192a05c6432813190437553fd88b64ff2a03c0ad02c22442a02c7850ce10346055822705da0342a01c5d7264d500698886eb0c86114a9ffc3f708ae114a9fec66f0ce61e1435e53fb8bf21b9426b53f988ea4cfa9a5c63f08f61a8c9a553e988ea4fa29fbc5e90b494fd61a1873aa7e702dc24b53f18c7e4cda9f7c1b501154fb628186eaa60f0a9c8e347798f161de498893070dd54fae0b0939ea7d306b403b53e788be026403753e5894203329f1d16122c94f863bf86eaa7bf116c3c2866aa7bb115c2eb8406a7b720644068066a7b3202c03453d78bae102a9ead16100d14f4e40087ff0e9e1eea9e8c08703ee022a9e7c3b10eb61eea903c5c7240d4f362cf85f8a79710fc225866ea793239c43853c7810a00dc19253c58916135a9e1c63f0d4e19ba9c3c477270d10f641c843ca783169c33753bf8c7e1a8c33753bd8526471a9ddc4e702894ee62708518a2bf04ac8af4897912e4ede40a8062a76b1abc2e5866ea7670a048e353b188ae174c339870b081524c642189310f3d20ce41993a8a4db1e9c93653af84d2))) (q (ReplayFast.packedGroup 6 0x15743db51b78a0246daa4fc475293d4f5e22b93d6ac5b06a423a857709c258b2a33c47500ed511624584d4a6e71384a33479d8352511234fc39d0e9a0d5c9b9879c8d331a7c225869883a75aa40e99494ad8702d40a756c187f200fc00b56bf81fe04c2b5ec7b923b60eac1c4488b8e86222ca8056bb8e921daab5cc16102c639c2b58c6f72d615ade2a395e0ad6b19643b456b386721caab58c6590e921da2b57c877239d37b678681651bd909460228250ad5b1bec179488b91161da2b55c6270abd5aa637a913c8fd31fa41a49176ad4f14bc2cd56a583225a42aefc6f52bbd5a8e3a4922aad430ed43dc569f8f865a763a1879ead3711ac9d1d3a326a55a663a1839710be21844029227110a249c3cf83c70aee1daab4bc86122795a56479890cac6311dcb185693a996507aa78c6ef29e1588e27396232432019ab48c7890a715a3e0d48fd0ad1b1a9ca77568b8e0e5a2ab44d689028100ae014802b10dd5a2e1a1873cad1310d403b5687ad0e05740b08f28ad0f3c540b38f92ad0b1ac43c38670ad075a0c75481a31dd55a0e0d6819f20415a063c88670acff058c704567d87f20fecae0495392a6005ab3dc7d322ed59e61d9805300aa0414975812904720c92b3bc705233959d611f82acace71eac0e1856aace30c6c26b562dac5a154a469c81f11a559be1a58324acdb05ac0335525854e5492b35c19f02ba01ec40c880d106a018c002813eacd30bd41328226accf15c42b55665813258a2b31c3692575598615c83310575597e1b181c502a5597627d9528acb71e3c375527989f6061493c5659864a4bfc1ae8274acaf15fcb0d565589fa1592b29c363029d54ae0be952aaca30bec11355bdab7a16c2b27c90d0e5d593601d8016ac971e24b1356498a7214d4229878f0efa12b4959564785ea099c11356458bea0c92adbc4752b6d4abe1fc92ae90af215c15c56438b02121a8b3c16922cd59061dd838cac7f1dd43755619807622bcb0c88d1087619f2b18d63100f158f61b48274ac77111413d5639a5ce146ab1bc44f002d58d61b1930ca70302d49c08503238258cea0d84b901d158c640e88d10d0558be2cf85f6ac5b234c40f8076ac572034a9841b3817206cc0a85629831a01aa945c17d2515589e0c483e10719589612a8226ac4705940a0562184c2027c16e561f8c8a54cab0ec5d50b861baab0dd5392a61586623e88af1152234446085550aa20674262808b083a0a042ee8684ac2f022c1018086ac2b15ccb09c467090d58461f083dd0d79583e2348467214d538622194e0ac1b0b8c1cd8874ac170d040718132ac1308d42f2c59d0bc9581e241803b0be21062b02c469090d580e1b18278a57f14141b392beac030eb413d55ff925e1e7a9dfc5cb08be4efaafec09100de0a4ca5355fb88be01c2afcc4e702be0502a4fc4e11182205c2bb943b03520094a4f55f78ec2196aafac27f00c94a1613f9284abe7041c26b55f18b9619b2af7c0ff248557b60b593b78a364edc46555eb8a02133405e8496abd3023c0e09222a41b08ac117823b2419579e90c8062abcb1e1c3365549aa92019aaf1c4691ef153d619694f4abc303dc48255df865e1cb2aeec0b925f20752a20c03d2881576e22c8404abb3013c1a5812cabaf49dc40555d581f6159aae9c9170e5d5746306872eab9f122425355cda9120bcaae5d0e72b864262ae4c64b266f0fe499b55c782ba54b2ae2c03b08fa105a9cdc47b2735570e2168dbaab8303fc26c55bf858609d2adec72f2b77237448652bfa57e0552adcc19f027d56de0d69346ab6b115420555b3951a10045484ae795ae100457355b18de61cb2ad7c5290e161e4aad6c55d2b570edc3dc55a988ba066403954b989b252e426b55a78e2e0cec079886eab4b036400b55a3a6da102a034c0ad003e01a40a2559985d20b9cacc5309a18a426420f90e68f031e0498455a183220e22acfd597216210b483b55978846109c8425595a18a108c6dd40418f120102abec0fb03ad0106020845107c2495c13b40f981fa03e400b5579a64a005aab1c2e904f5248601080648bdb11ac03c4041aaf213dc27a844d08921c7c1a795952b2e062c092811f0e7a09b435495630a6e036400b85ed12424e6c020492188a20a9c490928d05d20c922f6c451089217b4150869aaac71aa438f845108921f4c47e869d0d2e0a84ace85eb2ac555eeabd957d1b11567615082a50649566e0c887890a6d56660c883e10f120e1aacbd5952af20d3c38f84f708a21cf4354819107c21e243fe8537097e179c98891d305ce0e1a2f3c5bd0bcd56563c087052b27064429b5277a2ba205c23a9276ab2310ac776558f8d4a53baa50c749073652844855579832255e2ac6c5bb2621562e0818016ab0b135c20e5579ab0a55e2ac4c5f1083901a641c881100d15616153845104ed55e6abc84fb09ea1134ac5957909f613d422695852b11562e1d79589a74a075aac3c7810e1e14da496c76b11e624b246ad22711a956161d9928cab074be40eb5581856a08cc1e4557f88d601eaabec42f085241d2abdc42b084a10c46c3557987c20872abbd089035a3b0aa4ac6f5292955d64028926aae721dc48e5571995a1094663556f88a21124ab6c7230e421a5aab5c42508424212ab4c45104f5559e01e8418aacb02cc0735563889a0c5c0209266aac3) (q (ReplayFast.packedGroup 6 0x10b420f8be0af2711f4bc957d9980a332c3928723005e106c20f8cb0af871e9c47e4d9787fe365a9f2c15f003a044405693e4a60312040e2930102ad3366652842119b14e7e0ad939eaf7f139cbec57ab885a36e2906c41f1c8d30169068cc7085a10ac20f8beb2f563014be18cbaaf5700bc1fc9266a41b0ffcbd597bf241a365eacf951f1b2d5f6e3d386a911f95f660af8518a41b4834be197bf1ca9453615581cb22995f5e1e0857d03e15f5617680d4a72313842bb816909424e42be9c05f09ce590caa988a8a62b095c98a5667ac864d7445446838c6a22ac47a96052cce1a0abe8c0b902ad599e3ca9666af7f107c21697ab1b324834bdf97c384d24b3abdfc41f2f56391abd8c36304e95eae90697c32f62395401d97ab08fa5efc20b57cd85ee089abd5c3ff2b96438c23e803b0832177420b826b21d218d4be797cd05024c0c08397aaaf9b11cc1f78fc300be5f32a3fc45d28fd5f3e0c0953500e521e643c886caf9b13b444f53b982d24ee2be5c3db2e895f2605a817b01d15f1e05a817d01cd4ee625093b8af8b13ec0a95471864a4bfca38577d80be5df2be1d20d085a5ec468d97c188fa00ec20b97bb2f7f134c26697bf2c8e4bfabdfc3f90076005c9818277038a111405f97bd832601cabddc47d00765ee620b83f92f6f48fc00b57ab80760fe4bd58016af67524c22957b1a41a5ec494fc03b08fa105c26684d32cf210642f782692342015cbd9929f25fe5ed61a08226af6707140e580bf24f60c92bd8c03b08fa105cbd3d23f23414836906843f08fa5e8cbd297a72f5b023403757a38856107c861520d87fe5e8c01d84192f5a4a5c906859f2df65ebe2ed8711044d5eb6bd696791ca95eb6216842b2f5a36e2bd5d7ab26055eb6b3c8e64af5709d4bd4c3af029a0742bd1d7a32f4a59e4bd3d7a7084210bc6cb57a7a16e108c6d657a59cb6108472257a3885a10ac20f8d9f1c9a59e6017808d252659e4968417f89f605fa7cac02f24cd3c2e4188f0b02ce05b47ca4f0b90623c2c78b57a184520df416e579f85ce08baa54c03729515e7627381650a355e6e6d285791b395e6617d81892f2f0f741c657958886114433857938e461c9401d841caf2306d40a9578f89ce13846b1578d88d2119c893578b88d211946d157898c8a19babc3c5730afe40e2bc2c7230839500622d9400af0705ac9dc5731887e5cc2bc0cd471aba52446d5577f88ce5df62768872aef743942178da6aef31abcaf8577784be5d2abbac4e709c23f120a1c4ed0346050abb9c6450526580abb8c2e705d20e2abb7c2eb05d20552bb6c57b0b0a44a2bb5d2b3002d5da63198872aecf06743ca8554aecb1264aa4576389f654aabb0c0b502fa0bec07653ed8a0a4fb2bafc02f01264aaab09c57b2c255d762268016aeb711a4b21571b88b65c6abacc6450ce55d5e221975588a219caba9c8ab2c295d4617d822eae9f54e4031574d8902022aba5c2f504515d2621f844b0ce54f1e92093c6ae8f1c940838324ae8b0e140a4838cae87116c3c8819124715d0646688a8827f058409f532b88e64caab9fc79715f95cf607d8130ae77169c3b0866cae0b040cb824259813e0962445c7c311154e060b99380ad331f04b4c558186625602a5fc6db297d53ae23a94eaa89b057ca264833804620ca9afc05f26bd4d7602f935cad7b47ecb5e56b58dee5ad2961c46b2585588e0b29622abbb57740e7406982c201a2a66c45b299953de19694f6a9e71bbca79546b82be51aa9c2c47f27094526392914883a70cbc0e957398dee44f2b39c58f2ce5574637895d0aac31094ab0482180362082020c59100814da6011936885e30b8417856a9865e5aa2b4fc3972d3d5cde04e9628ac131814b04558988f656222f3c64d0bcd566e2c8959aaa0f0cbca834089890602229b5c1b926d54d6e0b1935aae6b116420557338c9a16929a0c0ff242d191e3239340a47f1c9491f52018e064802b98c44b0ce15cbe37582fd045d5cb68ad814696071e5c56acb0115aa1f34581568188b65a02b95c09f2e530f7416e523380ae48cc3185727a7664cfab92c47907f251a2b91c4fb02f214e2484c1b724f10b9601082e505c22424a96572187820aeab8fc3a705595c763c89364ae3719143c88672ae33116c3c897178c8a19c2b8ac26900b15c4e2708552ae2318d4340570faa8a5c36406970b9156590ab84d52b06c655a2b83c2ff0dd55c1607f84d12c655c0e38885daa5fb049497e570185ca0b8c9dd51a9a3521a5ab7fc3f928395bf600f8062adf7167c30c9140adf30a04b0156f789ea5bd62c68534a8530084a149530ade715fc24356f185f65b0409380e6addf1d8433056ed8ba21022484c909101d5bae3f39232a6cb13ec0c2853aa2fb05dc8be425984b2014c9b2805484b300cc018915f04b20162b73c1b92dcd5ba61ae829104e95b9e280817702a15b96322835d04f15b8e270954aac031914b0091c6adc309a4b6fc5cb04555b761a7873aadb709fcb6cd64323ee59b221cc15b08715b5e23c8416adab1a7c2aa56d3a2c256dab68c0d7002d148e2918452ad9f040c20e54738c8a51cab66c02728755b2e270851aa5670fec95954d988ba5362a48c15b292150f60ad943cad931c1439b52cda5624592290c3f709561484966518f8c961aac8c756c787e213842368872ad8b) (ReplayFast.packedGroup 6 0x532278c2fb2c9513be057842d0856107c6dc8ce721861216049868c85cb00ec1fc809324c23e54a09414d805e024c9309412815f301401083ef029a13c413f842d083e02bc6358c69201e35c401d847d04d6106481385dd08d2161c94f9020815f30140a684f122f20084afa880d1156584c216928d007611f420b80af247e46846db40af980a05342789179251a11f401d84172f260084afa880d115610b4409856d04fe018426980af2c0a121c67a8dbd086e19742d392e528e2578a057cc05029a13c48bc928d2f2610b42c080af1b6a337c94f40af8b0a15c4602814d09e245e4946847d0076105c26984190bba5e4c1fc80212bea10b440988d100c213d405782e5021e0a04a8280a91f2a4a7a172d79308fa00ec67a91211b7a3de492481cb0f5615aa057c581090a30140a684f122f24a3423e803b0832177401095f5101a22acb09842d101e224c405915d1026234442d856d04fe17fc02d83ef02ce13bc17284030b4e16bc2d492e50c6a554c05787190cf94b96060847d0076105c2698dbd04d2015cc02813089df13bc2b88499080251b432e866108761d849cf8537030a3f5a946c0212bea20344559613083e10b4409856d101609fc2ff805b07de32ac65790c71b3211a431a96052aa651b401782692c8655342b885a70b5e16a42008057045a42fc3b080af1eae038c06f8536a2f317fc20f842d30a600bc01095f5101a22acb09826b2182120c40888491026216c13f806104d2015c08692ef2fb64322278c14d07fe572cc3b8cef19e600bc23e8419082e17bc8d0964702065962277c19d03c64b94981414d980a008403083ff30f209fcafa8813101e20342b6885b11a22094455842b085a107c6dc8ce92046430c672802f2c2611f420c910f0bba45e47e9815d09de44646738ceb029a4a347ba44ef804257d440688ab2c26204c468856d101609fc02d83ef08d218d4b02946d2aa6043c33e85850b5e16a427784f127114a3623e802f2fb259120a6c47d005e105c26684d319ce03049468401029945e62ee83f9038a4c0c140810f2e42446488d8693111a11848bc528d818211f40178417099a134c20c8139015a02fc06696c125ae04342fc80572fb209948a7414da8da446415391a1251a4c0c0a680beb0f310ac88b587787fe4c22c3ac63523195f160bc97c4b0e70f840bb821ca8bb4c0ca2e8274ad330084afa88130ada09fca3685af10b6598415d86352a9a2044424880f104a2344088816703de100420c80d50bba44f4b4c867eb0e302a499c581981666062bfbc19104ee111429c57e5831614da932c16d0eca4992beac5a708025f54116463d8c7a4402af3c15d2bce1d1a8cac3c103e92f7e2be83c103e52f6e17380ea8c7b108485d44eb8c7a13ac43948d589f6055a3a3c15d28a1161e31a805b00ca204c405880d11a2554c455867d0a86121a279c79f11aa161a274c0212bea2034455881311a215b4405827f17be2f6c02d83ef2f16368c24386352aa651b42b8865f0e8e16bc2d4850b1b3613cc6ce854309d24c8c33e8901050a23942f244f389be18d45ef8bdb09020704341856b05020a143ca985d0cfa00442f2983711ca356c277890082274654afa410f88d25c42057c6352bea204c2b6954d0e8e203c412885b04fe059c05780cd03d6044c08782bb057e0a1c14297e4815f02bc05684f2a5df0f04bfb92ef057561be2d39750b0db1a542b2586b8c9e09dac34c1b530b5619e19e8324b0cb187435c586388ce44cac22cd97007622d4bbd483389ce20ca41bc83701a530166029629308a3952bbec4732ef9618605b84b8b0bf163427a8918b0bb12040e0808ab0b754cc1b1817708a2054ac2cc68f0d2a18a2c2bc635113d6156c26953b2751614e6dc826b1b31614624580e8b09f13140ce9712b09b139c25081630a31611660296293089612e26c856eac53023cb1458498e4a1c842b458478bc229a2c22cc05085a10ac20f8d1b181e30347328e47005e024cc21c47d0832488c2f781bf308306ec987983fa2be0162c1ec1c1054e4c0ac1dc18905f603ba92dc48124b560e63ec91cab06f06d498e583587f6123c00b583387f211f4a8292232482005c11f9831a47e1072c17c0b3002d60b63b08536b0571c3c25c582982223d8ac13c633257960961a98144b04718d42378872b04318d423788a0b03f0eac3dc48a588d2418a279c4f3114960760d184ed0aa9606e2fa841cb03302d40e857678166596247ec483054e23f4bb3808aa34b48fc07680e906824692c0bd7d31e2960560af9450afff017cbff58138ae635d2c08c5eb0839603e2348dbcb01b18d432f580b8c6609dac04c7ad0ebd601e02f977eb00b0bd41175803af6a0142c00c7950d415ffe2739552affb15b433057fb8f4e162c3ff57f98172005abfbc3c10b0a07cabfac58120cd5fce934806eafe3064c03557ef85ce1b5c37385db04595fb601792faafd7099412a8324afd312d437557e782fa05529c4c28727115f96435884d049d5f8e07d8324a5ff005c05992feafc30484059810aafbf021c223844b0902005c13e80832f530404bd454bb8af6498a924d24929761062beed7b502615f3613297cca6f306749bc547185f659a4b129470ac8b105c20c927b09a65912becc1cb05570aac9814c05980a5f64bc98be197c22f9c2118ca897c3)))) (q (q (ReplayFast.packedGroup 6 0x18ba16ec3df05b962f61738226b17712040e28084b1730a441e582d4b16f5ba499258b585360c92c59c2612ca159760c2965cb16305ac0b38d4ab15f54cc69e58ad817a1baac55d6e92ca260be12983f92ca2097c1929441305d619e1739866b1530a4cbd858a18d666282c53c2932605629639a945ab14700e412158a187be0b5ac4dc3df3135627e8e09686b1331e5456687c70f922bb2597cb2f012a2cbc04b98992a0a624266cccd90856107c65d589d883e3d5a16dc3e90d660b6a8d1d3d32a16468c36887bab137098c35982dca7f706ec9fd589985262cbac4bc41f218d6256871841f2181624e874842d1b796246a8f83ff311f567c6cc588da1c6622e2168db6b113025c1ee829305a945ae8b58dbea42b4dc490a9368a413218490458519a9246dc6af57fd884242fabd5d7ab2ffa10846cc57fd9b725eae217842321855316a628660adaf17ac9cd95670d2e46a426b86e30f6d5a6623a8872acaf478c1164895a23636fca8890c8904f225441380d49b2f5ff44094b2fa62e365c21583dd085e17fc59786510d6a58846d34d97a62e5eac1ee8b2f0ca2365c35a96211b725eac6cb8b2f0ca21ad41ee9621085a5deaa09d1890a39365eb74941304c6595cb4c8d97044e0b9c6658258ad335ddc6d35657add2504c13183dd165e016c1f7841f2dae11acb4c9657013e0164b34977730fa048c6568cb106495dde131809f26c1595e6a48dbf2cae36d2b4cd6e907ba0644c2896991b3232c412c569987ba0644c2896e931125a64bbb98871b796226392872317de5dfe01a841aaeef18d4c4183dd03226144b7496992eee621c6df8db70af2581445788a92efe23446af97f72655621e04f9168aeef614423c8419082e17bc26684d3064a0bd4bbb838d0b9e1df437556d7adae34c2bfbc2812f615a66b239440a82710b41318f63282643849999428a82710b459790eb21d25a6423b86351ec60ffcacf802704c60f74010805b07de504c16a8281267e58c440c87950f2e203445090e300c6137c23c858d02c215ac0dc8fc2a82710b48748635165e331c7b18ccb07fe567cb4c802704c60f741f794132fee163410190e330b653ac7e157f78322620cb7497f70b4e173c988987b0ec25e5cac9853905ea470c21f9885a882105aa09c42d004223ac4788817102a504c03182cb02c25ec47e157f784c608a49fa82fd0c624c4416597f706ee09d2c41c5bf2e655eae1ee8b2f0ca25f6435a96212f565deac40c37704f55cce2f4973297ef2fe45fb8324b0ff5104269841cb04b02b4c12587d84a60a3c16a587b8c6a196ac3bc4e10a2d61be2ee810eb0a70674c2d585185ce0ba41c158458876145ac1bc125263160ce17b9440afb70f7416a57d984c65942beac03522d15f1e872842121615b5e04f826100aa00d46d4562b8e3e1c843ff4b2fac56027c59783e90ca20ffc13082d52dae0a44147822b044e0b9c388915f0db6176ab6bc09f04c20162b15d62b165e5deaa62c02129895b2e11180fb043d58ae597947188565eaa3d4d0e109423d8a34cc6b308f617ac3d495670d32096a597d471165d1ea635987a8a8e30ffc98b86b307d2098cb6582d6965f1acc1f49621165d36a676f841f1da92cbe131947100b64c5cb6b8b2f1b5236c4b158477287e139c2708d5d1b565e660dc985a965f1acc131846b2ca2016c1ff84bb1b6a3524250816d287e2cbc27381771abd5b5ea388d30ad970a4414785910f0206443c4959b2b32594440087fd07121c7c9e792c7238613d491c81bd087e159ab15d6511a8d51c6a38962b2d315b06a72821cac571acc1f48263262e10b487094132ca22064b158f62ad3310b476f56458c6a58c2a38c6b307d20ffc2c887810f12566cacc95a110021ff41d8875b0e3e1cd4acf94412f324c5c8e196d70f751ea623d85eb116a18bcab3803f0e6a0c9434cc29b0f521a62a09c42d21d211dc99f828105ad463e23d85eb231d4b7e1fc93370d3a53a427c92dea73f00ec20b52f782d64bda9c4c15d03465f5a97bc76525ed4c3638c871b0cf94bce27d81850a714bbe17d97c6a5cb5e4c65a529f84fa4c34979518d82c2018a057c0af20a210b4215841f1afe417c825802f2cd231ac134847d2342105c02b9651020604c2602c42d1afd19fec2884d689df009420c40af815e439c8c680af308a301413f918d09de02bc02d83ef1b4e43a494386351026202c217856d10b62344872954d1b2e00ec23e8419082e19fc871923f2efa4dcc7e1983721c119fe2ee876130ba0a0415d867f07761e543e190eb0b1e1ff4946c61b0ff5463627780af22f242c42108c6b21c945e6049802f24c250541fc97931f2a60ca2d7c2692342035c02b44ef815e301401080612026439c13f95f5102615b42778d972ef6369c054803b08fa488ca82826b033a0a04874969928da16a6c378f6289df301401080af2026439cafa88130ada09fc017929721d218d4a36918d0b4e4394134975100ae3d8c08690e7004257d4407882502ce5f52274c269045512162bb96ca815f13bc2ff80af180a00841ff83ef085a107c2d4848504fe16bc6358dbd09d236dc234803b08fa10642ee858698d700bc04991628b5f0084afa880d1016016c1f78481282a07046de84e9260611a4aa9828109be1a0a242d3092b9633bc24245a98bfe09acc298cb1195a) (q (ReplayFast.packedGroup 6 0xf4c911449d8c2a08aa21cc03b2dfd006e6d680950036366400d843928ba36b47238469027e10c486181edb26642fa09fd70d29a9006e21c8095003607b468d8469012a04fcc58849d1a96590c45588a9101a0a4cbd880631a7a168e00397fe893b11a4c8f8db4827f02546a4803b08fa11a431a8095248a204c405880d11a245744559605321615c46df84190bba043c33e82810f2a4c0c0ce81c51abe04fc3c483df06a61fec3fe86b32d160e120f6c01b087202540f68d1a84b7001c03141ed812a07b4455880d248a353441a849d02ba096a24ec09500c60014a28825bb15234f20f6d6131b6d006e21c945d003607b412d8df487a70b2c981425b84b60f4cb0288ab101a4d4c0ac8f0b0a02597a1e9c5811ee1096ec9984311ee907b600d843928ba37d40f69605115620349a9825b31523c2a12dc1ed2c0a22ac91a88af11a220349a9803b08fa18d412d841d0bba043c14097b12d0d096e0ac923f04b6135c083989e84b711540ac8491091612720f6c57b1ee5006e21c945d0c2e006c04a812f324600ec088847d2f264e7c20c84d30bde096c0f6815b0b460714704425b8b0a303473586b304b60f4cca14617af6e51722d1d22326060b2c1638b0703ba2c3a0f6c111007611f40f685dd0831127629d95f72b6907b6b0288af1162212c46881ef26f2043a00dc01b022200ec23e979308d218d433b805b248a059cc8f88131016203c408880d11a2209442488ab2c0a642cb0984310ae24e7c20c85dd021e19f414083a1260654140ce810703da0eec24e84cd038a158430b91070dbe3f4c22a950f015a168c06684992cb614ca30bc095025e07141dd9793055e17bc30b86b30c360b4467b8fd928b602b4a3083508c2f25ecaa9874b0f3e24cc8f483c5064e0ca4a2d82e716191276887857124c600ec23e8419273e115488a84d70d6612ac9e98617081510e67b1991528ba18d46d69949194e39146518167248a202cc9490b3093a42d42408439232649144078809194a32a400d8111004a00e401b8047048a089c17a96588873457421c9944893b491440891891092203c41288091016059c02d801b022218d4bc1857726e6121424e84a303ea0fd4006800f0ec6201c02380cb10be0cc489e5929994a32a4c945919b232438aca5c5a30bf1652623e98a7273e5174bdb84cd09a600ec0e280bf07ee005abdbc03b08fa0fdcbdb939eb27b1c44375425b8d66072c12d993cb28f0674c5348899086222221cc19d038a10e47db5945833a07149ae8fb6b2872c3c0f18b06b283331c375593fa1ea15dc87e593d864a1cd42e88630b267174499659198aee43829e9d3d30ffe0a641db9302a8bb0254a2e99193266362c04a993b885636e2c9cc4311e9964cec99945d323264d62189096b26710b4a2e5919a8ba0254c9a8d8b012a352404a9891323200ec23e979308d218d49228813101a4e7c20c88d1115617742f79613090e642c087867d0ae20a043ca9303020e02545f5988d1b7e0f4cc995935a8ba567c2168f47326a38dac9bc1691c7164d6088803b08fa5e4c2348635248a059c4098811101a234442488ab2c26121cc858571083217742f7810f0cfa0a043ca9303033a07b41dd8c89213a4254c99c6b3314a1ffaa2ec0951b4e3954acf8f6302ce4914405915d31523f0c14980ad28b90be617c99318b9e08a2c97c431204564b60cb853aab1b171cac6592b883e362a7d5c15d1f556476224853aab2f1744115533b8932576a6d6d91d2676565c6d6592988aa4cb4149827506ca649e9b684ab080936b604a8dad081a557ac92c1c50115565e99d991d0852439299dd33b012a547a99dd91d012a4ceca738d88a6774cec2e89596b23b107cc8e592388623992c90c4271a35647604a8427323a5582c8fc5812c35647604a94e71b1557de2d395f6b237022c1618084b233025468d5917861a17f2a34c48128d1645604a8da6b227091431759118eca61ea21ec43d2751643e1fb9266a7174e2c02980e12bb564360ae8063101a22acb09590b8b0a121ac84c0ff09b5641e476946cb20b107c21590daa1b3107c21590d8a9531204a54590388563992bd2d7a5083e10ac72657c7af465f1ac80c7971cd563fe26f889eb1fb11a42338e78ae8b0e34ba2819aab0b1ba436f9584b1f70fa42c882228a83150444f58f981f6074209fc0ad027d0b7635882dcacb71df4b2d576d8b025db27c8c58321d93c96792816702ba3c42792cf9102c23c92c7bd53900c9358625680b701d135566aa816b02ba3582c7ad8ef045546ce8d986e5097d63cea598154b1e3128488458ef84be094c192563d852258f2939c19f24e657e2c76c1651fa963ae1d695a0b1d306441ee8791071a51cc112972ab1cf02f40aa58e5802e08f419258e386c60e0abd0c6af04c6172cbd09778a5ab13ec0c883632b4205543be878f017a4b5413d58e182ca49dac6fc58521915bd613786af2e55062e27a818b2de963760d18e98b1b7114429d58d988d23bfac6bc0b502e6039ac6ac19f2bf1634e1bb80ecb1a30a44b7258cf8a0254aa9c6c121271963363b986eab1971e4422d8672b1931b7425c4d559aaa35caaa1c47709da06b4aa158c78352528aa24c05528920162c62c34f0261630e9fa873b0e0608b2c5ac3ab0d390a5e14b98b497b70bac5ed58c182fa46d2c5fc7230e3e) (ReplayFast.packedGroup 6 0x553631a954cb2d71b9436984bca93711dca4d5969aace4f1210dc21b043e0d1c09959678ab64f12cb2d3f501cd658e2f0863508de1a02cb0c37104f5657e34783b50f6965760088054b2b70eccabe5959818e3d1acabd1bb32ae65563e39954b2af1efc5cc59558f9a2f025c9c7bf0f8a2e4aca9d03f20b6128479c46e9862e1ba426b489d913a245244bc021112e100a42bc85700f16546349823f329525ee282897aa7d7007c9f59219231947ae0b391eb2489627ec4f9364b29f120ca87540f8f0a503aca6d7950a71652601a859f0831651605780a2b28720d440b9272b27711e4c94c03508325bec02a591b80420fbc02d84e73235062e259818ab23721cc405945cb22b46743fd53678b1e4d9a970d2e12d35563e3c3958ea5ef09fcb368813102215b48c4939508764bdac69c16526a563260c08072ae9b00bcba658ab833e528ac4fc197016a634c0bf55d381e65834ae954878e0a521abf9c7f10c421ce23f9c3490e061fcc39d57e78f9a074abb8c217068e5afabb7d13d2912093abb5c32d24255c3631091988daf12ec05a933d2dfe1b5c8d393252e1a038c09097eb045a005c38792b2ae1b12ec05a96ff0dae469ca0d976aadff1b3cc6446d78dd21b5c25c56e38af2190207ec0fb01fa0212882d105221a15cc8754ad38f7e2b4a88ad89915e144162ba857921c1190688a90e30afe44122d2c6410b495a6e1fb845529d156fe04383b3010955c63a68356aac7175c115546784560cfcbf593252ff151760b28062a32b160c8ca52678926040c05f4f73804e519a5fbc7050e752fce6158bf3108a2f745978c8897e7499c5f9843117d52fce9338cdf08d60c541898309062e2fdc0138bf31016205c7b9807897e721149a9815917e5499e66f8845013e5f54ab88ce69ee70a04677c2e904e9337e131945c99b3067448f4cc1807611f420c4cbb906a05021f2c45907c932de0c6924c996711ac99f4c9d88fe4ad264dc26318f7172c1144c63831a57ea626c1790f3d2fee04a80ae97e70ba417383dd07052f76a3c8cee97a315ccb714845908a0abca3c95bf015e2f4464d83f724ce51e45e895bf108a0abc0578c9b273e2fec01d842719812f46ab18845055e51e4adf80af05ce09fc5e8939f1f2a0fe463d8bdd102615b466c8269045a169ca36969b19392f76adf8bd1108a0abca3c80af273e3e542268c5f2ac609fc033954702b25dbc6234bd1908a558c13f8309062e0b9c1758bd11156203403394c1250e05647b98bca97a356fc5e88bd787f200ec9334bd199be211415780a92ac609fcadf82e917ae2f446318bdd2c2610c465b8cbb260264cc2e88c4d196610240ae858109ce5d925e8d5bf08ca3364213848717a21604c998bf2ad370ba4953564d915622a44068817258556fe42282af2551558e66f8c0c809b013400b4cd9881a109418a831306120c5c66c8cbb192e109c9cf8bf699bf337c42282af255200bc04697f2aa6f00b449946e78dce1b5c173822f044e3cae13485da99bf3cac1758cdf002e0fe45eb4cdf85d2337ca59d63b00dd337e42282af05d2337a954c31506260ba413a827b0c960ab2795c845055e0c4cc87831505d2558c3258f2b005e0ab413a4f2b908a0abcc8782e90d0e337e13a807d014d323e053868698d31b9c36b82e70d0e59342ed822e908b31c47958c69185650044224c59a2c254b246ac8ab2a6e22a2422c8d5033e21140ae969b17d5235662a9401108a4aa40ac8c8f1016203440b88ab17d611ac013969b2876067446a964318b1323e0ac924526a605f45e548d585d20bac46a4c43850209d2422cc0d108a31540c092a8908b56fc6068313062e04e40e6819f08d621140568c432bf220e445696429887310ca008bf29887208421684992bb6323a422c19f08d60bac422809b1276005c0128077102e22a45ed97f118852f6e2359642908b21146219667179521160cf846b19be2fcc2c0815f09ce52cc42288c303de1464086849917b5337e66f966788d6067c9a3965f902e22a4b2155bf981a117403782e92b7e62f2a5bc8a92c0951860cb9460a967205c8ae9272a5530c4c18b82e905d6053ca59976e99f752dc4054c5985d20bac62c92a919f5593613198bca8f30ba4a9f545d85ce51e2a00c26131793cae638945d07ee0bacb269401084e32b25ebcf2b17ae109c63d5451a8a23222a30c7912ee15176a2e8c709e5710b4795545d99120254a28c42d17d5500604a8dad17b94f4e17591a0a6031404980539f805e643a9bcc1850f3d0c0618083569ee704d40734933815a51323cfc4fb2edd168e13185cb2ef20e04114425b8b8e500200dcdad003624cc3cf825b1c8e11a404a8f7326f246f46cd816b2c8622ac454928b101a356c2d18062a6f33dcc234813f237a42fa8c9c15d1f7545668ac946c9ee70254c47425b8f3e24cc00d8dad1c8e18d404a805b1ee63674b0988ab101a464c8de8d9b02d6096c29e5193812a3dccc488d869ee711a409f80191ee646f4865990d31523eea7b9c42d003241ecc8698a91f4932962169934961f10c48834b0db276362a583c15f2ccd0026004800d2aa524ce3cf8dad2161094e01d847d2f26094c12f893292f702d41b397e68f3f1e7c00d4933a8b6646a403c7770c2d1e7e1fc803b24ce5e4cc5546df838a629a30bc8010ffa1cd43d5832487a7))) (q (ReplayFast.packedGroup 6 0x2b5cced8301081251249939432923b428cb1d840a8d93244c48688df23f216dc36484a486031fc456b99db06f60dbc1be8ae72b66678454f81fd075233fc32c8af515b22b143e586ef0e925aec491891d121e21dc18095b099ff2b5cced836f19fe40b4c3381671f563e0254fc37b06de2a7c32c91472ad2054a8a3c06105f65ae254fcaf5158a2a7c3e586ef0e920d64ab996ba8fe31fc48a356b99f025ae47ee5449a14609fc8205147a28e51223f8c7f1042651223f8c70706825a2c39d944902620f3c3f887df009e0124bef862aa8931c1c38f834105ce5a2c39d83e1079e04c409a986704ba5122a19c3dd28653eae06b8b6c96d30d045b44b7386823eaa5b6d9e3047a09d25b4c2fb02652c865908b6916da2dca5b4c5150a262da2cf2cbbb1536619acefc34133bd678eb1b827a96db14445b64aad95762ab455c86ef2d755f7e17f80d706de0df4173872330ce5d74b1b875f25665f7acf0cadd08022bdabd2c4fb09ee02fa56bc34115ae3eae10b99de9ceb5f1c84b4dfdaf4a38f2684d00702ce3d3256bc37b06fa0dbcab4963b0a712b2e12a822a9537612454d4aa3814a01240454a9d835a615254dc71f0e4a2a6c62d8d09153a2a8a564cfab2005232e2bb88ca951b2b5c5464aa5954a05940b18dfc954b39d40b08f84953b2a74552813b151e1f2c54b4aa595961f2c5614a9d953a1f2c5524aa3952a2b2409d8aa2b3bf0bec0984fdba05239b40ae8fdaacff37d4b3f8e60b3bb11042278672aeab115c2055749ae922a9cbaa856ab3b70dbca9f542782da54c4a1380d489e71d0c2a483a309e50d661cd8358810700bc04159d9a44e5a72cebc3390466093a59fc7cb0f822cfa58fc611163d647655c860d15692ed62bb85731fe12d462ff85fb16a1227644e8432950b2a3c542854915312ece5da8bb2964710fcc8e4ae5a976407a570d973014d2b5e0ac8ad716452a9e21f84430ad52a6e5708ae5154e151454d4ae58a8e152457259d583fa44161d481d08c834414320581b807e11ecc0d59d38f962ceac6dc44531b56746586908b2ef72c34bbd59cf887e1062570caf115c2153c54e59cd8e3e1c843fb4b5b8b9618c25abcb5b0c0e184c5ab4bb787522edac79c53b0b352eee39083ab30cd2d6e5dd860b16b52edec7981cc976b180cce74b59b39a29c25aac34102612d465a886030c2218345ac4b5196a2181c3058b5496a32d443098bb497672ecc3038bb6b39f18345dd58f3b1e6053ace6c60f1395672e28a851314655f7e12096d0807300e4bef4ad78a2a144c56b59c9883e4282593d7c719192a365918a8f0a1e2a32591ca9715ba14445774b2196462c9c2878b2087cb023c1f259c7811a659accec4e10ae66702c9dd93b33395c2e235970a91974ee40b488cb109607bace2d2db2925670e013962cacdf4584a1d540d80425034a1d4bdba35253b203bc46b033e01dc40b88a917b5491e0d4949a81fb120c017924700a60154adf80fd2cdd1d5e3ab87b2b3831284aa545bb8d5a16eacdfc239055961ae8a5986b26d966f69b695a30dd61c4c11751838906460acddd15900cd536e22294dab19b11143269492ad075a0c7c9968f1d3516ee2dd940b0efe171c33645bb8cde19c42e385bb31993a867f181a91d4151be2ad946eb3731b943708506b36f1b9436984b8b36b03eccd9c55d03a166c630f920ab35f5eac84b44dba47e005c209810909b552960c9924ca89f0fdca52944eb35b5294a7059ab832651ea957c479255d66a60de81c32fd517062e08406b34f0574cd3590d80426432a5bd553296d669e93b880b2b8d55c643b9570b34b501c8ad95b6b20f641cb02553ba5965a6aa1fc05b09c211d4a1f5359a6b254ecc2659a3891e12340aa55d7a8ba0594aeb477184660ac4126476d8eda1b043b8433f85ce0cfc19259a18736473accfc36d253d525637a9203292946eea0791bb32aa2e6accec035275a01548df96fb2efd666e343818f831e029acccd43b2996584accbc03b2a0a6174054418b88aa062acc2c03500ad655e0d19984a81f1e54cab4b938f8e2e4a8c6c45b281d329600f918c961b329458658a384ae628a121c2a1048552ee0ec94baaf0f1604bc3468d97ae1a3292ec47724b916962e185a4afe70d24bf9484f816a213a634d1ad18d155c61ce957085f3099c17c545789fa515acb3d39f0d19617e35895e4afc3070cc2f564980625f82a2cc10732cd040e081945898cb2114632537b832e5922293c47f26f514862938520ade30624b78524ba882492ab0cc4732c31524e2289492b32b1d5c2295993970a5a845d559918d121592aaec0ad02c65572cc7c0b5109e1b5acc6c70f097945ce04f9172b3171194b2f9298b3130a049a7598788ea017440b8873001a50ea044d24701124f1acc2d4910af6056c08892d2a49300d492459838c6a11cc340582387e2608acc0c16508ee067c9ae880b29a60004002944caaa3552440984990ada5542ab1c2a7038a5d32a02c64508b650129d8c645238e00bc1fb95630bae4f5c9d8801704ca4ff424792ff09794e4e01a82690ba2015c2038409087e4e4acbfc08d0d0d65f601a9162b2f72feccbcc08d2359650e45599431151096e2dd825a8b4b17c42d2597788ba65d60c78072b2e702440575971816e4db291bd46d246e4a62cb7c69723521d62cb6c1590a3d) (q (ReplayFast.packedGroup 6 0x65c17d84ad01d9013663084fd262212542469005200658548fb953128ba3c8c00c965105f603ac0268d6c906f08bc030827f2e365d44b0f819b27ba3e4ca9f83650c8a09dc1d68f0b28f20abc17682f506ee0dbccee866d106e02a45488a9715161bdc15b8a87047209cc35686a30c4e1ed454a8a99066a222a41bd53f06a65b84a2f90151e4e3ffc617801f015a128441b545fa8be400c7918c2f24323292a2fd52d10164574617842b205530be9ad93bb185e02acabc478b88a21e2ca2f48cd8c8a54fc22f924d0b960de4339485dab7e07422fac03f0bea1062292c4830a49142e285954c80570a2447588f10ada00ac466885d115e497415d87c92c09576607c8130a5bb169c113810d05da209a292c52b0a4a14c496e452189621482ae7c2692ca1573622b975528ae2bb2ad9c77b0dd556c625780e8ab1702e4c7a52b58c7e16542cd847f0d4a4ad28b7c05d2d3114b68b7944e89e71f0427945238a5a148aac2c87b10c65aa2abdc7d329d955ce0fe973caad30774a7c54f783ca53c28f0c3350de6077ca7b91e1242554661a48738aa030eac3ac4aa3954602a2989c1e90a264c4ca8053a787664e9aa5cc3b32fc5513e37d913ca8931c14b6e543383d60f1aa13c34b009e576418f81d30bfe09ca08bc045022d487637786130e55486e378872e82130424ac5519381e60784a7a411b81ea046a8c0c70523851be637e95cd049d1b1e24594b8894f1be41798867100a22dc49384a70d8e1daa3abc75723f619c28acc4692de5451e0cc87913299410623584691bcd3fde5f98c89013b02745ee4fdd8a5212e27d5c4c533853dce31a8477114d2f161808a92813b331c6388845165e337c5e28845013a31c266fd40118e12fce638940118e22fcc66f8ce69e4313842b993b69c6345847b94bf398e23c847188bf3198d3c866388f21012e3e3a790c5ff1e422fac2148cac9e4300ec79094cf1f1f21146634f21862e00ec23e829d2b0938c660682e905ce1a1c13a82c38586089a410d33b104133be1498cee9c370c5418482732fdd31a670d8c6905ce22e4c5e4c6998d2385618a83091c29386ec5e826918d20c5418482e9255209ecc5e844f1f2a09ca70ac273317931a61748c689bff486c9434c69b17a0b1413a4bc5885a2f1204ec09d18d137ae28598229bd345649434cff846a5dba2a6c6ef33ae1efc42989172d650e5e144847710ad00ae234863511d6233498688f110ba205c144925d22f601ec15d9661072e00242a6802b0e9657fa641c4690c6a4c3440b828924ba45ec03d82bb2cc21d0c1cb80090a9a00acaff4bbbac1223962ce88e511ba16da5dac2e705d646025cfd82310152dce3e3895e96db181c5314b6997f64e7c6414b5588d6215a476c8ed090d2c864098adf0ada1264c16866095ef158c1db81070f6e1b8c26e4af5a73611143248405080e122c9974aef873e03cc4354aed8ba6513a038c07116d1053e5768aef0f7e2bc206bc3e1079a07f40388b7306f60dbc1be83410266035cb618b6d33c901c65b9807106f60dbc1be834133be084c0fe83cd07c208940a74ae7844a015254dc03300a9053e173805532ba00cc992814f17762a6a571cff7176a3fd256fc021243a100a56ecf9d02c23cf256dc3fb07ee110429c84c095b32cd4ce98b3895af1c4417380172c6e5d74564c75f25652b16c6d968095830e9c16383ea95770e9c16483ea95730ce4309872e956b057c0b281631c2a3fe4a528f2095671bcc3778b9e956340448c98e48955f2b2471c4aad87561eda555c3ab0fbe0faa413c02326d212844134aa98d92385cc9b8dee86033c2c1808e0b1bee056c70d4a899c0638e40b18dee80e301c4544960a953f39ec13f9134951b38c43b28e2c951301c4071871315ae0d041738acb02620f348af891d8dba12f2440c8811f1e3c8a440c15f02d23c3a038c2fb00e120c6cd797ab2af501c61a0807102610c061808dff1bd50c060b4815f1bd101c6180837b06fa085c5468070825b058c7004071860204b456b837b06de3984b1d80708fe35a54b5d46c98d923d240b390028d9305ac0b68f2286b702a45fd80a48603084c5aa4135803e509a096c12d04260becaec822a825b0d041808217026a0df41bd812d0d920c0410b87f133b610241ad82fb09d220c454b8a91152a56cc32c860d215520c60b5816d1e4209fc79746c995762a2428a8aae86b7085c56b83df0b3504b618082170fe22b5c1bd836f06fa0d0454f86c915222bd456c8ac515ee1bbc3a4891d04fe0becbb8812d10622b8c1ad887b1102573c0b393271fe9247656b99db06f60dbc8168cff02ba059c1d48fdd2d863e02364c34106fa0dbc3f88301153e2b5cced86c915b62bfc200865912391b261a0837d06de1fc41808a9f0d9218343788aa90ce91b26378834106fa0dbc3f88301153e2b5c556827f0cb2678456e8afb1562183436482cf0e5e0ce45554ab188124102556c301042e0df41b78ad733b60dec48e95b333c2100467f87bf07562b7a554c90d11e62aa45608add0e9219643b74aa988021b2254fc217323a2ae455a8abb155e1bc42008a9f0f7e2af455b9519245e2ac416784891552129419c91f92c9d2a7e54f8ab886031fc41bd836f06fa0c04590991d15722ad455d8ab30f962a7e54f8aac86030dec1be8a8d06012a7eb4a86748603) (ReplayFast.packedGroup 6 0x5abccd759dfa882107278bc71d060e22fc2654e0b9e2e0f4470559d5907a05c60b783d102e159feb3f8f1587a23c52b27c13b2c9d674e022976eb35f0cb4b56579782765e5acadc0c9018a25baca6cda91d895dbe37e976eb22b5a1c71b58f7818a3dc28b8c21322e163a643096a8af2f03ccb2756f5a3e61cbab57d6af10bd5a4e391823f06495a4634b823f0d39589e22b85d70cdd4bb6a4292ec820b00d402a81052495170622b85c0a90311acca18486a88f0e4c1198331288d314e3b2857f18a54e7631f86a30d2d4bd607d99d497bf12b425a92f496cf04345ef46c38ba25d422dcd387051211dca4045b58b6a1b0c2dc4a9d8aea2a725b1cb6316cd23b62bf88ed273955f6b499614a81f1e1c62452c9847252e2942d95b043d46e69a891b924fa4b227e8c0212be91e2e3c8878a99074d44445936c958b13e43a8853a8f175a043c58ac498b711acc7b4c53a50a54e2624c2fb2c4d2ebe5d38ba90f9a2e3a1e8cbaf02c20f446af4b038b225a423ddc21d0e7a024c91d4537842a015a1e8d9af0f76059c0b08f932f9605646298fa902c2315c0b381611f261eec04f83d1275a0564be582af1fee14dc5818fd3084a3ee21e8c16118ae1eec0b381611f260f741578ff707a2027cc3e915e87a30564be587bb055e3fdc29b831d1606059c0b08f930f760564be58c830a6e1e241e84b0388aa6784294840487a30f4404f82612e520b5414d86b495cf0d741c1453782b205840b38f932f961eec1578ff718a6027c04a83dd16061644c7d821f0256316c6248537087e110c7e89673264a457cbcb8ae715953f4604f821f012a656cabe82db075e0edc1c3968b0ff514de29b92390a7255f427b83af120e0e1a62dc09f0b22087c29b98fb012a1154258923932b655f416d83b732292c0e0b08fd902b205840b38f932f961eec1578ff718a6320c1ee8b0302b205840b38f930f764fd4bcb4b0396064c5c7d4845524725af2581d317013e2b54c4c858d281e1ad41378b032b420eb416a4b03813e3f445818c5b04b13f4662e825898a7314c641c45b013e1e44ba198e907ba5bd4b46838d2b421ac49e7968b1fb23f445818fd698a72cbc7ea47bb82c2674cca687bb015e677ccf38fd50f7a007cafa841f1026202c2b6885b11a209fc6298e9b1f7254447eb8c832a99679e00f8fd52bea107c409856d11a23f6474d8fb908d65444a9c8fd72a9a1f0492e47bbb29a674cbe5816702c23e4c00f81590f76679c2b8858d32663ec47d684672a715bbe2d396ef0a71679e62b8fa918aa67823ddd94d33a65f2c0b381611f26007c0ac99e71f521154be5816702c23e4c2c881590f124f0429c84f907c21e242c8838d2b425a2c1ae80410f761feacf6c455080a12ac2588407006a112427c98f527a652fc37559eb8d121feacf3d9e71f5167a623385792a71679e22a8fd504fe57d4cf38813086e15b432e85a7080d679e22a827f2bea54e4409856d265a169c330876124723f642bc8fd0b3cb4664b6495b4aa7354e4afa59e387c24d9acf0c455080e10142de85cd09564c44b2d8538b3a705640b081671f265f2cce98fa9284a1e442eb9757319619b48c6863f0d79674ece999df88563f4ace9d9c32e863f447eb841f08ce3ee432296810d5a3f642bc8487115e22a446888c1263658dace1c63f0d465a02c5cd8b904b121ce40b863510e600348bd4baf975e66be0b08fc2b2cf5d5c29c594d82c23e6ac9bc4ab2f674c44bd958f58e4a1c8c20a425b8c8a461412d98cab13f57d48b0917a975f5f2c5d78161086264cc7e9586789561bac9979732b05b115427b84f9265e102c258982c975f05845d7582d88a24fdc9884bb1a3b61a5a5d7c42d1f512e565d78bb10f9a2e52be5c16102da3f3a78acf7102ca3c52914c8a9102e4ac42f64b818f0e1ab43364b7fae7a0d04be5922896fb0c3c18581d496cb032417946638cc619a42294b6396fa2d943df8b6296fb1f1c3e18b7c96cf2e045b387cd16fd5fbe22a84b3313d096e27b844904b55f8ecb08072afbf0cf41a2822caee30e941d3827caebb113c220970b0ce15d561ba827aae5f5c2ccee5495865e5252b96c7730efe4acab85c77b0f1a4acaa15c4e10eca50aab61c29f238d5ae622f86450ce649341bc953e98c7023c63156b3830251eab52c319061609ca90cd21926b55a660258837002d57ce2b095f2ad2b12acada564f873648ac0d78843908621f2126c233056a0932b1dc39329e158de3cb932b0d0a10ec2ee8551098a5dfa9e0c4f52d49231e25083ef0a32230c4638873112618cc9e09368a9c7231445094e30a3523c6b39915e91d709fca3688eb11e2205c40a917b000257d2b05c80d2e1557fe2b9961aaaf3155414087950d39517e0bd924ca007024ccb34fff8c8a117c22947df8fbe1ed27fec74906b13c2e0d695b709da5cb26b6c9112b6d32ee9b6972e985f4ba42434a99ab6e06b427680ad1976206254ad267082d2a460849648809b09fc0269024906f594405997ea8c9f193c1b2827a809b20dc2eb804d0b96408c2159012911702dc4454a87899a10720a2d53f06ca5872026d4790c8a3ffc63085cb2a7e17542e1953306ca401c1a98f932c3a4acc0268a91015602dc7918161194a202c8ae814526b613b48018a8720092a4621884251ada46847fe4a87a30a11e42128ffc9117))))) (q (q (q (ReplayFast.packedGroup 6 0x273c4e586a3347e27343df87cb13a227141d587b50f7256b43a0875b0a7e15644d289bd138603dcd20833d13765284a835a41a45e0764108964f130d68fe39f89cb089e11043108672b47b272c1a28a26b45b1f2c50f58478f9a1f3c52c57f392fe1f344b84979810e0804045473f862a0fdc84b460f889e09da18ac5ff345a0c5439f89790cca183c1fe83f914d6482c115460f862a25e46349a2d0bfe5fcc30798470e425c2ad18c6890bed611e3329633347a1f1cd189846b47b0ff41fc8a6f24162742c23c3fd07f2288c90589beafe719946348a5f0e465c2aa7ac6110c26298a4bcc44f07f217fc1fe9a2d062a1cfc4bc94f50bee1a2c13b54f58c2629aa4bcc73f062a68b42ff85e12c6625e45359a2914da27243df87cb068a29bc528922f0432255a4bcc3fd07f225e42fb4bb787fa0fe452f920b138d25e61fe83f924161a244e689cf0f7e274239fc5ff07fa0fe44bc85fb061a1cfa522c9cf0f8627424bcc5ff062a25e433291d9045525e62ff9a2d2c6629b44bc8a6f0f8621545114979b45a29b418a85ff0bc2113c220897914465fcc3394979a3c6280c37d963307ee0fec00a83f906521f3c528919f2d9225e40758a372426031c4338f3310060f04a7a8a450e4f156426a4315ac6617fcc239a2d0bc20ff41fc8a69241617ec18a830d06322edc5ac8727144e0facb859a1f347708644ae5a2d8bfe68b4c2383f734723224b855a39889e11043385847889e111cab698468e4f29c41dd963307ee0fec39387c73446298453a87210e9e3224b0e5a378e421d3c9595a3186fa08bad16da2d34622db2a27c329289d2db63018b6cb4635aacd185a358c0628d2d18da2d0bfe68c430286092cae298ad18c603138d68b62ff85e10d7a471cd1882272a461994b19868f33b668bc3048a77345a29e2d19c887041a0e2ad18da31240219942ee9633089e111cd1986a1346a258c4b087bf12bd68d62ff963307ee0fe4418860704ca29dc53c87c30f8228a452c821933e568ce34791c6b46317fc2f086bca3e747cc4f35a2fb456273ac23c3f907fa17dc1fb8c7f1932611c64f5a27a402089ad0dca7114d218244e54bb7889e11048ff87390e0619aa2f0da1b2c66113c1fb8447344e32642f08c9f0d4e55b22f0c3f707f231fc390871f06461c8c2268447002a17845358a6f0f7e1f1c3cb8a6d144632541ee837306fe4a0c6d68bb6b45368a45365a27889e1104d138c692e1619cc1fd8144b45b1f0c5145a2b937e1f344e65a2994d61f345115a27a8f25d72d12ca7514e21f1c5135a2394e629c43e68a26b4430fdcd108d8cb43f687c52b5a2187ee0fe4843842720f1687e53987cb14e1687653a87c714e1686e22784412769686653a87c314e5685e0d49436b42b0d14cf95a13802600544a9584d88820ff41fd965b26c950f6c26943d03c24ea2a25c0132895682622684472cfa15ba4ccda09135a07ac4d349939332103c4c95a11847617f2d07c37904f56836baa8226b417519450d5a0983c2077c50f5a07848a5b7a95ed2bd26b552062c09480b31b11040395919b286590abe2c5cb2e5d5ece38984beacc709140868050ac6743ac1fb83f9249e4272a5dc3f707f220c2a44c6f30e51506638485daa6ab0fdc1fd8015024a58ca960c48125812bb622b8aeca577026c0bd806aa3e303d419d91f10e594886a5d99188be70c3c91045a1806a105a249c81726a90ec622184fd080e663420241059c0e37cc0b18e5682070494081858d041607fcd039419088a110c21f966324ce0ec42b7410385d604940918105087e11e420384052832040c24780bf03725f14c2485690eb64db2082c2eb024a048c1fb8105080e1014a0c84b1091e13d4a8780bf24fe16840bc97b2820b111408281c3154e0ec61d89a04820b115c940844305d60044092812b22be09640829a09040e07ec10985670206499c24984190bea17bc95d85f30d721d6c8e987b529121024b3b870b10015226a4487091001682694082eb0022048cbf58054820b4a0422182eb02562a9c2b281fb020a040ad03c2eb00220494091812b0b1a085402a914f340e506421f84430ade49c40815419880e10143879418b40f048c1758011042a015439097eab40b0ed413e5a0389ea0fdc25884ab25d968060bb81b925756186077986101cd67fe2e58e64b3fb538c45559fb85d602f4b0e57cb9ede15d47b34f859f0a15e47be5211af9648447a4553daa7a4da23d4c7a9210967e62e597f8b3ef13f4b0e584589fe5872bfccb0d16f75dec842439796ee2dec3e28b70848300d412085fa822709fc1cb82890002044ab37d66f24895226381932f0e794b2691a88c50afe1d94c2293949c530d2c96446c58d8a16ca096d7cb025a38a2443c345059e48ba1e2c8870789092e195824b29120bbabdac7030bb546ce38791b2a3e727d43e689f286071bbca78872d060647caa5cc2652f6a016237cc0312ff10c1607f80fb0add0bce1a383a729720c9407f856e822f0cb437e861105e61be443383051006045a416c0f3072a21aa08dc489023620b425459f58dde1f2c39659f3874e0b041f547718df644f4a44877091ff0cb406186fb11fd53d607a94f4b3e307e403f80a4b3df0e448e75697ad2e24321e2c3930789679e900866cafe71c0cbf9424f846a182c127416fad4605bc41e887cad5f) (q (ReplayFast.packedGroup 6 0x1e4ca8489910eaa268c37f9213131a55c442f537b85da26144cf921102c2263c18a963307fa0fdc1fd87610f86268c1c3909923a61d943828f49018e26428f0c985133e467cb6e8703133a189c1164985a42205844c783152c661f343e887c7134226544d1950922a21c2c38689851322262c8f089650b36265410a8938a42305844c7963307fa0fec8ff9211133e1f1c4d1899d0e424812908c161131e47fc1fe83fb0e3e2674902cc692cb547feb19844d08820fdc1fd8015134214ec3e6899f28924fd4382900781ce12fa684ca7114ea1efc5394c318f8a29c256dc70b097d278e226870515b52106618965a82c3278c0b0844f1a1229bc4204d09841a2572420cd09002a039c4204d0984262572420c44f347e210422680151a120544100895c9a132674226844107ee1cfcd1d853893c7113c13b816113c60b1c4ae4c97874e62d2636c3f72135278e22789e32ee20faa4f1c33d068e058422784412fc6113c1fb801504f60dc41b189e282c3058445cc44f04f60dbc45c822698c30cf41134841888221022f0c55d23b505860b085e116b3113c16482768bf70ff41fc9a308bc30c5435f816192ba113ccb08160877b298432c8a7282c30ef40b08315089a11041fb801500e617842fd82d307ae0b3446d8a8923c654648ff870501da14ec5544a8996b2298246dc3fd07ee5eba2fdc3bd02c2113c46d8a890bf6317e56082768bf70ff41fc830d068a17ecd0d4a89862a1afa46dd1e3069247fc1c583a507d51adeb19844f04ee09ec560868f06e60d245ea45e18bc20b4c4ce45e1862a1afc4ce43bd87ba0834100821304320c54b1985e1077a26744ca86b7089e09dc13d868f06e6268c3e089a0877b11040398015089a05441fb83bd0e7f484454445e1889e005453780e6877b1104226844f347e14e20b0c315089e113422083f7088e00548558c99192e0ef41ee820d0402086482281511f5e01cc71e827f131205840b28f4d26f642821dec3f7062a42ac902844f08820fdc0398e3d077a262413f9045058e09da1dec3f7200e325c64c8d0902ba05ac7d790a112f6613425a92b2862b58cc1fb85e1062a1cfc12283bd11b6183c1d38c5f22e2422c6308c6d240b0dc4a4c4c6d8026493402b80a898c30fdc64b8c992e1611342208015041a080410c924d0a72054471e90a11f5e15fc0b2899498bf236c39f824507ee004c1fc805510612f565ea8c5f14ba1efc52d4c5f8f8a1f2c53d4bd594ee29e43e08a5894df0dbc13d49e7935a2654508979712e9278e07399151339236ed03873e908301cc106806e877b21041de873f048a0c542f0963307ee275415889e7144e31a4d038c992e1628aca918a290f7e56f4516486d87fa0fe43459142908317844de43bd8bc226f42f0963307ee0f0463683bd18c2172c1fb8c5f2e5d0ef6636873f056e236c18a86512c662104d0c89e31386186c31083bd0b6316c453d87c914b516c63e787c314b90ef62d88203077916c64b087c312c50ef61de83c1066209141fb80130b62258453d8a6d136a085438c82351302015c02280f317aa505a2d8c3bd066209141fb80130f86258c5378a67136e085438d82350dee16744c180570b62011407988dd17aa21b2420cc6d0e7e236c1229633089e113422083fd07ee0fec0098015108219ac539895d0b8e1f3c8e98a57142a083c1018215133a05444d8897d00ae04ec0228d5898f74fd4504484191b631b439f86a310824fd41228c7a908358cc1e082b507760ff41fc91f3228a657cb509a290e821d6c29f8235240a2104c2387cd348e15644af8a171366292410780f72c9e267a420ca7712c2286452d820f040608544d089b510822602902c7cf0fa229da636d6330e7e0ad446d83bb0bc231b490291f32b7a688ad0ed84714ee1f4452d520598da0fdcb1983c1062a401c39f82b7056a236cd1c89e10f9e478c2f0919f240a56f44f25205a3c65b2418a85e107ee00540758f4d240a28cc0638974a40b48144f495bd8d1e1af2902c0c7019224dc107896498db0c54b1983f70e7e0adc46d801513c6270c8f189e10f86282cb64919f01d628fc902898293c71f1c4f14c6198da0f0463048db91b60fdc64649bd87ee40fa46dd4792e151cfe46d873f0e3e45dc184970a8e7f26f446d91c7062a58cc1fb83fb0e7e540c1da94ed0a7e29c419a87d114ae45442ac89b1148e03dc4348a4514711cfeb198651062a1cfc4de9a1d34920ff48e383f90d46450cade8a6b34960fdc1fc872518fe103c5245a4bb43a692446d8c692e1556f619a87c714ce29bc378859d2b79692622784410cdd68764de88db2c661994d0e873f0b8e690e22783fd07f6486e8e9827a937b236c4de873f062a26fca508a290ca20ff41fb83fb07f2289c332920f1442288c378859d0b6223744868fdd12e2570450e840f20ed3f7619d921a948b1c2c7ee49c394f21f0c53b48db91b6690c39f48dba38e26f439f83150ca258cc1fe83f9137e273cd178a450f9e45144e589c513921a8c31095ad2d42271c4d2853f0ab21bdc2ce89c30b62103c07b88db239a132ad23d633308e1f343e195ad14f16916b198a2b14521efc3e58a2d2b5a287a4dec73f137a6904d21c44f088219c431199dcb483113cd1fc37304f5528622784410c4e189433749bd937a272c332822a937b1cfc18a85e12c66) (ReplayFast.packedGroup 6 0xfe40649529062a14ec51d8df70a2a3d642108f7e862b58cc3e683150a5214b4503452982b258ccd0e89c324220eecd1187cd07fa0fdc1fd83f905c20ca4b56885f1e765fcc9a08a49097e1c74368995f23e60e4c2949a2f241e0d2cd1488e1046e21aa79dd6330f9a68744e183f707f6079425f94fd149203d447f4df782b258ccd0e89c324221c841dd9a2318d21f340b0844d088214ec51d8515331a37dc18097c51f022cbc79d827f13bd59060b096330c1228cc31095bd8802293aad7c1612402189cab8ca61080228e2a94d3f502b25902064c0c927ea0564b1987cd077668744e192110a5a542451d80c52fe668740ac844100e60c0410a895eaa130fdc1fd92058e261302296c159089a11041fb83fb240903260ac96330f9a0eec226844107fa0fdc1fd83f9019214e429d878f3446270c503921105c20ca406197f32682292425f871d0da2657c8f983930a5268bc907834b345208dc29688e181e203dc09881ff136514a61c9871d06520b8411982b5289e217c430886b110a03c407b83c3136607641db99b2819358cc06483150a5214bc1a788b7ad56630a064c7cd07ee281c0648841897628ea297d95b13fa030c4b9452994720324502431587ee12ea0b0c315116e14bc0ac88410f1e14a40b0838706c62382982c5b1145a28ac3e08a1ea3c3656451348b7916e0c5438f97b4916f478418a48418a520c542978159002a03b4a2480e68f1f113422083f707f614ec38284be8c1329cc3e78a568a534fd418ad4990a5e05640b083152c6600543c788dd0a52270c3aa83772b5e03b445b8a3b140e29c406488410c1114a6b1981610f1e23742978159062a00545148a27145a1efc515875506ee56bc4fd80ed0dea14a48fe957091bb6584982478f82c258cc1fe83fb23a6476c3c788dd343a28a4d168a2a91bb14bc0ac844d08820fdc00a83770e1603b429a80730e7e5b9c554478f87f60ff48e9875b0a5e056418a844107ee0054908950906ee56bc3c780ed11b95426227875b02c258ccb819a22aa0f1d6cb8142ff87fa0fec17f91d2a423113400a81550bc205424e1c9c30f9a1f1c53d5205af6614ea83fc2151291311e390874f18d24aca56dc70b07ee0fec25c4529ac6605842978c4715b628b43e28a1f0a52286c06483f71e8d311e6348a2695b71c841fe83fb2cb522deb1983f707f61f1c56d88b70a5e056422083f711ba14bc0ac8985889a0054a9448e187ee056422088dd80e61cfa45bc52f089a11040ac853507fa0fdc1fd80150f1e210445b872122a2474cb2d815118d2311c4d8813b142922de51f80c9141521061fe83f707f630cc4204609862a1e4c8fe85b78e1a08ba297c1612c660ff41fd89850c1241fc45b9755242216dc29799610e42237452c9205340d2376b198161130a182483f88b72eaa48442db852f32c21c841fe83fb0fa2481452b45b7b43a14ac1139a230bfe0ff41fc8623241e68a42db88e111ba20144869507140e513c53b55078f9a541c50445b7aa121f3451e8a650b3a1bcc2db550994c629dc37b9508a42322dc83f8161062a58cc22783fd07ee48442ed86d10e12688cade89c32e07657c13b55bd862a0fdcb1988b724220ff42ed870920fe1f34ade5211aeaa08ba67fc3fd07ee5c0a45bd07f2c6662d467f88b72d56686267fd07f316a5d54908831507fa0fdc1fc822b0e0647942ed96dd0bfe61344be8a05139629a402283330df633fa45bd6ab240241fcb198985316a5d5490887cf0c1214245028a5714c21bf4a27852b2f2e219c51c8a47116e12242525a1bb44e08babaac985089e5d52d06ca57340f1f445385961b2c229743e38a58b2c31f443e48a78b2b329d43e48a56b16b1c7c30497b587fa0fecb2d830922ed5dc652787d114c5574e1da868f337d41febb8898520fe08ac0b08a21062a0fdc84c95d313f61bf4ab896ab1451574e1c08a2b0cb22752ab8ca2107fa0fe44fd822d2d52483c4328a2311be1804a84c59d0b6d4dee918822ca0ff26140b0844f20fe5d545159633089e089c9008a2934461efca848a2ca0ff113cd074609930a4dec22781610c12683c5154609ac660c5483f83f70ec205841fe83fb07f25ed45149a230e2e1efc37787cb213228b450f87650c1217fcab8822b3456173c30a833923a6288c5068235081e28742ac8af704da269cae98970aae309a4d104609ac660c541fb876102c2688c84c876514521efc51690a10bf6288c3049a2f2ae21afabdac3f7062a0ff4bb8984d2f6a5dc4b55822ab09b1884313822aaee30584513537b930a5dc49bd5847881e29a283fc3f707f241fc3b29078af2f0fec1fc8726aee3113cd06844f2ee24804baa822eaee358cc3e6876102c25cbe2279a232a12270a9bdc44f26f6683c4c2537ba6f656f6b198a770f8e29ec0b09a23089e5422ab8c3f707f2098c1308830aa1309dca0bc44f32be1d6c13d537ba3c24842994c7050971484618a83fd07ee484438185db0c4229ca908c3f7002a4fd4504822d069a2fdc51e9211130203accac5211a33e189c53951e1862a113c38093290f25262e1fe83f70bb61894113498582c20c54b19898f242226144cf898b0f9e1f244d089a30e021d3c3c9498ba3c2262c4c293f5133d47864ca8985133e48440b0898f062a0fdc1fd801505da0ca48f0896501ce4dec4d087010982))) (q (ReplayFast.packedGroup 6 0x593c29f854f09aa292208cd63309961e545ea80c9145629dc12687f3147a23844c0833b11c607641028211136a268407980c502320dbc4158a1910ee1d341ac48e3819228ac126837b2c66132c3ca8bd50fe6113422098f291c31134223821700e20c142cc48b786de2b5a3f9c4cb019228acb1987951a121fcc16989608fe71e54b1984cb1a1231a40648a2b049a1c4c4298bd5067a1fcc1f54853889e113418e83a5159121361fb83fb120d1fce10c8960849b0584126872787f25f1a126c4cb141209345328a770d831bd419796972ba109361268a3d0996032451596330f2a34245ea844f07ee0fec223801507f218543878a6d097e12e429580e7068e085c9a08abb149627d435086c08d970c6418682d30c1308641f5424d899658cc3ca8d0902c20fe412686090c2a5f1a304c3fd07f2483c116424d82c2182412684cb2c661e54684816107f2188cbe3460994da28241fb83f9139e567c2658a770dea2ae44898851065e093a265d6330c121b2c2d884cb02c21fccab846cb94e61f0452b46c18cf6103c86346098996178e1a488b689971e5406481612c664c142d88a2714365c34a3240c982c258cc1dd80c90f2a1f0c98289c3343216c4b8682ff947a09362008a648193032453d963305fe68741dd8a77066a09345328a772c660fec1fc860d2ba2242c48b88e3239a178cad689b5291e286426587271495132e38b80f72c1a58cc1fe83f9046217f4d148237081e47cc265853f2d41178ed1186770d1e1a248f99a29046e178a126c24d2c660eec17f80c914f6688c4169a29343a29dc19a8609345e1b2c1da868f32be1ee4ad6875b0a7e15644da8a1914960e54171840f01ee3c5a126d63307760bfc0648a7b14ee1824d1791f30c260cd41268613066a21344298877122e1cbc1fe83fb0d821bb48aa91d3143120b630a85fa8d97688c11a8233345221b48f9460994ee58ccd1183fd07f2483cd148607044a0bc450442ff81920bfcb868a7285ff032417f8a728b630fdc1fd801528921c145fb886f0686401a17fc0c914f60cc45368a6502c216c431389cf08020bfc51e45b18192478c5328161080228f4382937a8663186c2fd42ffa8922604199804518f6181411a976e84a361348f140c9ac661f3c17f8251019216c4304995f0da248c4c26882c8193094406482ff02c2262436588e110da1884bcb83b50d1e657cad687b90da21d6c29f96dd246214a41ca88e9138228dc4b98a2f0662283a474c401138e297c4bb8a4314260cc6198823501ea103c1718f1691c31b2c41fd57102c11b2eb1983fd07f60fe4900870323ca5b74b869a191472272c4be8a692f2e474c198871b046a291c50a848901ea0b8c1c88307117e103c264425181920bfcb1981610d9609444c488e1107e6864b868620907f0584227844707f25e5c2f095ad062a1b44b6e883f23ca5c3434d483faae21a24474840113da271c52f89771486284c15a871b0c1620fa474c9e9138228dc4b99a35145e283c15a871b107f011407a883e91c305849008621062a1b44ad792248c43299c2008a3e84a358cc3e783f90b6218244f58af714825aacb198609138a20b41988233056a17fc30d862114a2293cb20840f289217944ba88e910a60942365c2ff2c661f3c365860913d626b4b5589c511c220b6416970d149d238615a96330c1216c41fe83fb0bfe186c528871b2c825124382897523a603cc0228a11107f0b8ca23482d8b4e595a365c0c905fe20b4b5580c905fe2624416883f2e1a058447085ff0c361b2c4f689c706621dc49fa8a008d971bdc32c84010d9526261fb83fb0e0a21bc8ff84b88d9727a44e08a3705660cc4119859d0d95238617f816100260fe48cf80572f5520b617f963307fa0fec4ce9a1913e226c44379797072628e4523871d11c22984900870313965b748e9833104660ad44be8a1503be0b8c41691d491c310040b0483f8192262417f816110de20fc900862711c2252e4a5840112a9238616899dd0d7d21be1fb83fb0a564ca241fc161002620fc421c3f9312120fe02b94492dba275c381840113b1183e4f6840113d114a64d7840113510bfeb1987cd07765cba141c75b32be183a0f2c1e50d121a3cd14823723e50796118963334460ff41fc85fd345208dc11a91f3345e0ed4b5082c50a7e0ab403a81b110860d5a064d6330f9a0eec00a8159019203044379a23343a270c14180e712fe506c07482ff03ca285c1c8883f13660edc2ae94fb0a5120fe1fb83fb027605bc28484b885070564b19886f343a270c90883bb344603043e683f90a5a26cc0ee8df7072a038c9a08a0711c2292417083292d5a285c38e80f710be21843ad91db10d620fc442995f0a7e06c41e1828323e537de0ee80c102b200540768a3b05fe145450b8391027605ba437c159002a21bca2493f501d921be0ac801532c914a6d1485290e360564b199a1d138648441dd9a2301821f341fe83fb0a1212d48e98a1705c60e4447080e312fe0ccc0f2816f027626ccd2394590d1e29248f980f5046e21bc43d91d091c303040ac8015140e039c19496ad10be21dc7fe89b30a5b0edc0ff99b48a531c6cb1989c3343a0eecd1187cd07ee0fec25c91a70e2653f4caf8a07149247cc17083292d5a0e4c11b885f10d603dc4d98315876e5b12064c1592c661f340b0844d0882) (q (ReplayFast.packedGroup 6 0xa041198209245e08448f782b1127e02a405395a9011615742cb4211867a25bc3b8896a84130abc16991ef126d07fe37781ff055e0b244b689ef046a47ba0ffc613245e0cf4a0b91ed13c907f60f280f7023229e44e8861303fa47b450541fd823203dc53c86ef18d201b4022844f089a0cf41b7871115761d7c42989f725660fac1198323055e01c48f7898283cb31a407b806d008a04640b081e514f2188453389d10dde5f7c55d89f704661b045058713109a214c4c183eb055e47ba0f2c1fd002601b402280f703ca0d1c02b816103fe02a4cee8ae083ff07941fe83f9061a2d4419e895f05e2250a0fecb5900d907960b0801303b70fe491782d300aa624207bc06d008a04640b0834901ee16c40ed970d0c4248bc169894a83b701b41a480450232113c39d86d114ea0eac55582950fbd03de07b811914ea076c1fd83fd0e0a474ca4c41db81ee0114036811914ea11342208533107e4804b289a1b0e0611341fe83fb002a474c1bd8155331a0c044ce4171ab7a28ca07bc5e300d903ae169893c80db04640648161145a01b44fd80f7144e5c3419880eb1442288c4b8832d0802180c50d8705246226fc11a99d2822f06b47c940f7819203dcb198a290f96287c022859881ef0324b198a290f96287c03689fb065e0b8408c8a2d008a14fc2ac855d143a269c07b8171141a1d2408b81db120a286c295859a83b7032451498e9117505c607b80c914521c5cb199a23023228b41fe83fb0eb6474ca47995f0cee1a248f99a29073e08dc438830711ce22fca89890514421c3c50d41178192269c514806d13f6263cac2835880db04640648a2d0e4258cc1fe83fb05ce4fd451487cb143e01b44c781172566474c3a08a0d03ca28740fe853f0aba269c0b8835901ee076c43d8971117a21344828a1a83fb03241fd83fd023228b408b91d3141a0b8c02293f514521bbcb1987cb143e01b439082e725661d049088717344605840fe89a7348a0edc29681cf0cee1a3c34481d112e201d48f99a2901e20cec1cc823710ea165c14689270a120abc3b78651015d07f61fd83fd02320324516811723a601149fa8a292c661f2c50f806d131e1134220819d02e2076c4b8884d0a76165a0f2c3fb07fa04640648a2d022e474c9fa8a292c661f2c50f806d131e0fe42ac8af704da269c0b881db12e1047622083f900e62ac208bc0c9008a4fd451496330f96287c036844d08821c4cc79406d8192045c0368a1a822f0fdc1fd80e50a564812036c0c9023228b40b0844f07fa0fec2008a210e22486a022c0c9089a11040ec806d023a079450f8a2701d6045c29c93f50089045e064811d00da289c12880c900da04740f28a1f144e03ac0ec8191008903aeb868a2102c251242008a1a808b27ec513801512e2011450d80eb0a1e031c7b84045ae1a28841fb83fb0e0a130491880c1137e011408b41e5819204740f2811d019201b42d88a1b089a11044c7853b0a2a41fc4c78a1b002a25c407498f682df0fdc1fd8705098104762278a6f343601b6b19816f023a07fc03687cb023207f4d0941ff85a60864d0f411d82de58cc03687cb0e2e046406483fd07ee004cd118a2d143e07fc4b8833b023a28341718209348a07e41db855d062a080c33b868f0d121aac353829d2422075c36891f33452176c0788399046e288443888e72a250826064806d2c661f2c50f81ff12e2082408ec119019228b4b199a2303b21d6c8ed948f0bc2657c29f85590d12269c8f98a1d042e68a4079839f046e04720ffd63300da1f2c0648a1f023228b40b781d9089e07fc1058171052a523a0b7d63300da1f2c0ec8119019205bcd118a2d143e08443ad91db291e1784caf853f0ab21a244d391f3143a68a41cf80f7046e085c08e907f12e1047638b833b023a20ac8e684c710d5085e1fb83f92b3d0846b19806d0f9603240b78a1f0422080c4a44211819205bcb19806d0f96287c104c1d902e20796107894882e3005422681570192269c506874907ee263c1ac813b10f621f4431883d02e2142428a8a1b03ca25c442689fb09760cbc06096ac83cb0e6c1718119019228b4b199a2301e60794ad3416fac6601b43e581d90232004c00a816f02b207f45ea9a1f12a60eac1009171135a25d41418a1105c61d241cd8ffd13ce21ec29f95a7303e53ec3478a51046e27aa0fed6330f9605bc0ec82050432085c4ae893b12c624dc0fe8283128907f607983ab12ba0b8c3a4839b06b2593c43d853f2b4e607ca7d868f12ae08dc4a0416f82de084410c893882df004c00a8995041a254a036c0c9089e28a453780c91452281c470824d00da25fccd780c3133e08344af406dac66687c52c80c91452046453c81d9089a110400a821303fa08244d98151133e14e403685130506285c1cd813b1c1603040b7424dac660324514811914f22384d0f844f10be21dc126897f03fa08244d9899f1ffa541c50b424d821a219c40180c91452281c4708a59089a11041fb801512be080410689b30a72039c8c9884082330324b19879509962f5468481190f7e28a412687f311c308644af47f3ac661efc3a69499074a0fac1a28226849b132c064963302321efc51487951a122f54227833d049a2aec1b7827c8e9b0b4c4af424dac661efc0ec8205042e08444d9897f133e03cc126836f142d09363a183fb07f2) (ReplayFast.packedGroup 6 0x21dc39083fd07f629942008a3d227e282438991d30dd628643a087a30f4a24e61c8922b078e04e40ec81e303d626d4c7c89808e9331a43a48a2b107a239cd054749943e28a437787cb127228842fd8675121a218447987491442100450d83fd07f6474c389893f13f524e650f87cb0dde1d84390882d1446181c49c493798d21c8449b8a1f145224f44168a230c0e239c0648a2b0f7a1bbc49cc729121a218447989410eb61bfc49c494194561bbc06487bd0e93283449c874922ae5aec50d85090a265424072898e927b24dc5148c69144217ec2008a1b107a03243de8675121a23cc49e8c690802286c41e80c90f7a19d44868861127124fe1979738927b31a441e80c90f7a28ac1fe83fb0e26474c50696b113a924ee07284be92735aa44fd493798d223a4b1983f90e4e1acc825841f20a124160ed80130d661ab431180af014e075407d80568bf717fc30985fa91d36874d1b883d0e125dc42008a330fa228ea473c709346d238e39083fd07f61d6c8e986ff0e262102470c41f209517ee2fd86028e6358cc3ea95d133ea1cc45328607105a29b2429cc690fb6214c06445b798d268dc38485b6917f076c220837f0f0e0f84438c07306b521ae811857b21c91d3604e82af07d518f60ed844105a60864054837f00e5076e438895d0c7a1d340ed48418fe628ea0edc63d10e2076c0b0463d908218f23f9c40114c5076e4a587f310e258cc5b9895d03b61c2443548bd880225da45cc7090e1a2802443c701346e0c24b3d487585ce1c34375487183b618f43f5895c90cf683451347f38fe6252231ec63d18d2257231ec0150026254c43388712c66076c22683fd07f6111c3bb9a3724fe258c31e8ce290e31fcc4a481db0f922574435cc4712c5219e3f9894903b61e0c38096330fa2257a42fcc3114ad214e3809a369083076c41fc3f707f62912401c0e10e16200a41ec70b346d20ae2118daa90070fdc1fd853109811d360b0970d129518f631e874c8fe769040edc1db0026015429647df93ea21b4536463d8a7e151431e894c8ee30fdc1fd871309711dbe22784410ce2236a3a6c5491275180602287bd07fa0fe45028a7103a617fc90586008e5f274c0e989de8e2f0e449be99ee8dff0ff41fd82e732791b2e38f87210ff11806534860114c116c631285b08d830ff41fc9a1083b725740ed8960861f0c3c18f82728d6f11341fd844707f2135426c81070ad51aae19792032bbd18f61fd83f9020e13722cec33b066628a214ec6fb0dde281a0edc29d0b3a0ff41fc920f18d2076a30bc3f707f239d2305c3ad2a7d076e3ca844f07ee004c22383f912ae52ec029860b0c2e38a435089410cf6076c8569081084a423a30bc9570f2a0fdc1fd83f912766824136894d081e153c83d90b50856434a305c3f90e4a1c7c4a6895f081e181c65f460396da2edc3068a6a8b6719eca8a439384725c7a14ec0450b66182c02283fd07f2483c30b89630fb61f8414e86031292076402287bd002600544ab895f12a6250419a86ef0c0e078c0f483930e5624ec49c890b076e03ec43b81cd02720524b5189448c07004c00a86028c2f182c4b1829d008a1f6c4af89492c762502305c59d18d2111c0098085010e0fdc1fc883100a62c9c71446039292254c0f589368beb28a4cf78a168bc7103c85b45b38fc6258a2cec8b90c46189c2ff83fd07f2483c06487bd12c2255c4af8955129224fc37783350cb2167439595bb0b650326064804514550466022811914f51786ab590748b63113c22083fd07ee1c0c33885da877b0ef44ee45af889e11043388cff03a62812296c3f707f2567c296455d8a8e2932296d8911b15084618b821089d71c0c4c544cb83222c0a263c6ff16c90ce619c921c873f162c9e0439b87fe5dea01cc29f00710e663de96e2866f1fd436543318c1a3f72193c5bf27ed0c562e88406860f0d1cab942e186922aaa06bc21301ad0aa615498a2859f1244af942c988f617d2158c3ab307101163b08044853b0b14ae94295a52e4ec2146c2e728cd0a0eb15861684a311ec96f424d88f65b5a119cc4d25a9085e00f926484230c3cc3f4209888a524a0ffd8bf261507f6234990a8037076400d41e588e613aa0edd9050c7903de01a85ae81870fc4c10406d87fa0fe4cd84045ac6603dc0619a1f17aa01b4022844f03b61adca47827a83b758cc07b80c3002600544af87cb12a503ae05780a6818703dc0618a7100da046407b80c314ea0114064816107fa004c1fc86ef01d60abc0ed81e513960ce4309872f121621dc0fe89f11582451402a862f2f5507f64ee877123a228141b78a1483cb01b4022811914ea032437780eb055e076c22799f304ed076e1fe83f9068e68f44be91ef046608d44f8914514d103ae036811914ea0eac02280c907d60cf4d1e8a050c2647b2061c06d008a046422683fb0026111c00a83f901860d14167888733e617cc1f583a9074a26dc045815730965a0a061c0f700da01140f281fd105a076c4e689c901d6181c377871707560fdc1fd922f0be6505c1938347067a26e44b489bb046e0b84397890b121a2bbc43089a5335e484c2ae83150182030c4e081d10da2261c0c284c083b7058400981ff068e076a0ffc82d03fe29ac4bf860b066e1d349179417067a27cc503877113bd07fe0098057088e1bbc19c861303fe)))) (q (q (ReplayFast.packedGroup 6 0x4643de884105fe1bbcab8862105e20cf435c85ff0e5202bc0ed80a7121621dc91383590e860ff41fc920f04ba297c2d9860f055a5c7c1d69a0b33de0f1a1acc0c7065e04643de884105fe1bbc2ff8729122621440219571138e18b443699d70c1d0cf619e81da865f55c419796330fd605c219ec2d1045505c60b880c70c420fec1fc833709aa0cf42a28a43080228ba19ec3f931290cde22684470d6e1592197c2f12ae231a406386211082076c1fe83f90f7a1f1c3e29a0b02e20b4c19b863d0d7a1aec2fe862d04e25c2c18e860885e355c406383f9065e0bc408c432faae2031c3108841089e0cbcd1f9a0a865f0fe43e3963305e31aa4be3429d917a25ca06fc215009e029a063c0c701be0fe4be3989104db09a4318424f87ee0fe498441eb94ee1aac50441e987ee0fe4aac41dd87fa0fec43a40df81be031c390874f0dfe28140ee813b05e107760638a7082770ff41fc85ff0c26181c0f589ca81bf031c0ee81e9144e031c09d81dd03d229ccd1180df14e107fe1fb83fb305507ae9058a6883d31f940228a7283bb031c53980c714ae04ec37d80c714e20cbcb4b99f48277031c50280c703ba011409d87210dfe1e8438883fd07ee004c1fc9a39044a176c0ff831f00e20ce209dc0c703ba2814063813b008a1c8437f87a10f7a0ff41fc91450bee1b042ff8a2714e227c44e582b50dde0cd41e2872a83bb031c539413b8e22113c22083fd07ee19c42ed82250c5d031e39081db089e11042238c69018e0eac3f182d322e258cc02281dd105a239c536898114ee181c0f48a09067a0dbc37f922f14321d040ec82190402083495f8a5b136a2684079813b06b2593c43e857533a907a63f18c6911ce113ca8382ed03b61f8c0229a3323da273a0eec0c70fc601140ed82d3075645c42db898114ee299419d83310de2243443081dd227a28220eec44f14dd031e63480c70fc20324a819a37107a239c8a8870d0a5221042fd9a0b066a0e540f489fd146a27a40f5899103ba275c1599209227d07ae0ed820f2d4d07a620082f11171037e0f495de818f1d2406f80c718d223a4b1987d50719031e26380df053a31a43a488e907fa0fec063824f14b2281c0f58a1723a61c3c11741eb83d6298c13696b113bd09b64918863289d07ae1c883f707f61c3ca278861100a221449381eb2d7625fc28480e10981093e26380df053a31a43a488e9066a1cb406384c701be0a74634874911d21c841fe83f707f6243448b886111e647a4127870f23a61bac3a0876b0a12513c26089ff13f203841c881eb12dd093e48688f31226237c3a484c701be0a7463488e90bf607a4500824f0d8a1da2127c6590e5d031e26380df053a31a43a488e92c661f541fe83fb04da1004063871502e21fcc5c391d30a1e1cc43f883c6818f1d2426380df18d223a4063892310c6243ca2789ff140e0cd439840c798d21d2447484c701be24dc136882d0a26110422696330faa14cc14e82af0e420ff41fd876b0eda1d0432886eb018e281c50186070b9e441a063c441089a14cc0ed8329289e219442885472fce29ac25380c712fe081c2c48623015e029c4e68043049d1626220844d0a66441a2a3c3f92ff9144e28784a114b227fc5288607292909b614e8c6911d228ec4fe83350e5a07a64868861289d037e2638c690e9223a406f81e904da151c51d83350dde144a2a3c7f30de60cd4289c72d121621dccf78375078f283c2008a1284db0fdc1fd8713127507ae2ce943283d3037c2638c690e9223a4b1987d5089a110429c81eb14b2267c4718a170fe6298c0f48513072228ec37b96bb0bea249c4bf91e90b3a0f1a0f5c44d088231a43a488e92c661f5429c80df098e1c8419a86ef0bf61cac4868915122e23cc46b91e90a8e07ac389826d023907ae634872107fa0fec8e986eb0e8207aa136c01507f203a4ce5826d1ee225d40628a328a8f1bbc19a844d088214e40ed83fd07f60d042fa811d2ad214a4ce580fb03f61dac3a09707026109b60f48513217e107c2c4411d932210044cb40df898e31a43a488e92c661f54390844d08820fec41686ff0e821e8c3ad80df0a72151c19a86ef03d609b408e8731121a23cc8ab876b0a2626442fac0e32a1104763778335002a11340aa874114a228444ca8a410c0e0e44207872b29e2242c0ec8877245a04720f5c1eb142225d44ca839129ed07ae37783350e622434479876b0a2626344b2839103d653c22a3c015089a055452c899f142e07a428983910a8e25fc2ce85f48a8f29ac4cf81db07f60fe41368a49081e047486581fb0a8e26ca06fc749098e24dc06f8225139a0adc4ef45f5878e220c43b85f481bf31a4474801307f20cd406f82250673015cc4840df82b258cc39086ff0f421d6c3d287a30e82076c086820701be08944138923121e1cc419c89c4904f1bbc2d382ed2c6611341f6801507f21da43b58651104e33fc482890302ae3de47b198171e51131e634874911d258cc3ea89370e4229dc52d83350e62242c486891710ee21848f4893d105a29b430384c714320e441e381e3136a0edcb548a090dfe1d043d18938898f0cd4b1987d5055e1c840ed83fd07f61d6c8e986ff0dda1c3c5048a3d292a131cbb580c1134226041039427139e0adc4f0493d98d223a4b1987d514ee296c19a8731122e47a448688611216) (q (ReplayFast.packedGroup 6 0x2740ed844d088e0fe40fd82152cfa159cc4a819923a60e22064c09d03b6011406480c7089a0ff41fd844707f2037c0fd82152f8e59f43998567312a06648e9838681bf0fe4be380131086015c063801501ce1e3c0b783f90c4a04742978312808b02741f0844d002a02740ed820d0402054410c8213018e011408c89b527ea296c4d0844d088214e406383fd07f600540738a0913c6077451e91d323ea286204ec0c703b6037c022809d0232032417082d314e5027606f80c703b6113c04e834918bd027604e80df018e1c04227844105a20a743a788530cde05242988792853b0b440638701053a037cb19809d00260b9c918832e85cf031cab8886f23c10b4606f829d018e004c1fc920106710a7606f8045018e0d3ca24873b03bb031c380870305fd074e0e9841f085a36720e9c82b21690526063871f0192214c0ee84eb2ae1037e063871f07fa0fec7c787270e66690c3bb80c70e4e0fe4c4880131f1e0fec38f84410b76093c0e980572cfa0ff439986eb013a113c226875f01be1fbc1de837509d5037e226844707f2159406f9895029206620e9c3fb018e1c7c1fe86250c4e1ddc1de41718df6513caba8768813b031c38f844d07fa0fec00a81710e0202743e987e71f1e1bacb96875502aa037e226844707f2624435b8bfb03a50276b1980df18d202741848c650782289a06fc0c702e21c0406f871f07fa0fec375875507061fa40634171818e1c7c0ed8171053a046406482e106120b4cbae429d82e2113c22083f92f8e1ab4338417183b611040b8887083a71594c4a81cf033105c606f817107be0e320b8c0c707fa0fec022811909d60e2c17f870523a5037e1fc9891018e1c7c17383fd07f6037c3bb93f481bf66340ed80df06b62fec063870706860fdc1fd873b0e7a1acca258907133a1134220853b018e1c7c17383fd07f61c1c375844f088e4afcbec830081bf031c38f82e707fa0fec38386eb089e110406f94a1044a478c3b9867281bf004c02b96df2339031e0ed844101be05c40e982d1053a199419e8843018e0e0443840c783a605c406f829d0cca0ff41fb87090bb6188c3f580c703b6004c1fc805703f61adcd048230867b074c06f829d0cca0ff41fb87090bb6188c11342d183b60b4435986b111b50b360c0924c853b0b3414e4313b13a3d8a166c1d302e21acc393429d83a605c406f80c703b611342208013088e0fe414e87fb2f8e624431186ad00ae2fec200967d042a56a4039859503262dfc2b7429d83a605c43fa83e1079e031c22684470d6e15940e9817101be0fe4be39895120a06620e9c17101be0a7416687bd03a6173c189813b14e10c4e3de85af14e1074e220844f0ce20ff41fb85db044a17fc50281d314e10b3614e80df059a62fc3b742cd82e2031c14e87f901be004c00a88b7044d0a760b880df07fa0fdc1fc87090f0e176c19e829d055e098cc50809d0c5e62fcb23829722850a760638171059a0a7406f870907fa0fdc3c383130bb50cf61fe83fb062e0c8c3bb43138f0e076c00983f9062608549529890862702bc0ed844106b6029c039826907890b361ef88be82e3037c06381db07fa0fdc00984472c6604643848359344a05c410c830906260b34d0a83450c120c741d4970b01163cac0534313818e0d64b199a25067a0462184c30906261d321acc0df018e0464384963303b6113c22083fd07ee111c1fc86650bb6188c1ac91fd067a23741e292bf00e60f1c20096510602085498c9595165e472421681048803076c009835b0a6e65121e2c381044d0d66063811906b2037c332870907fa0fdc2ed862307890f1e4d1899f0f8e263a1e2c11918d2076c1fe83fb00260fe4b2d95a906460c445f08057042a0d6cbec813086b3037c06381190e120ff41fb86650bb6188cb1988dd067b0df4113430385120bc6010942281bf0fe406f989082e3217c53a40df8e4e037c39182690c59037e0f4817101be1c2c06383fd07f61bac178830311ba58cc3ba8ada86070bc406f81710e160ff41fd81e90dd61d5439380c703b611342208447002a0fe418193411006013c10983470aca055431892f50fda0b4c55d807315450c0e393801325490bc60b8883f01bd0a7643387ff2c65092e1fe83f90bfe53d45b68603176e482c30689cc81bf037c3934231b12a06660cc8a5d0aba26da0ccc199135a15144d541998a92153c52040df818e046406f87fb03320f8408c4199818e046406f87fb03b61fdc16986ad02e211041ad807307ee06640c984ba81bf031c08c817103b6113c220829d01be1fd4181866b2fc60d6a06fc171018e046414e85ff0f7a076c1fe83f90ff21ab435486b3015e0bc4021833d109a037c316886d0bfa0c7c118830d026203041ac83c51452281c4f982b504950f1608c87bd292a282c504854d13c90d664e6949513750cf60638171067a04643fc86b3053a0d621c8c2690e4d0d6613482f0867b004c197c3f906710c0e2278441018e04643fa866b03b60b345448631077a445a178c1db07ee0fe441880a9014e1ab4cb9429d83b60fdc1fc820f0b2212ec9aa989082e3031c0ed83f707f22104ab8832f02320bfc3de82f103b205c43fa82153416567c14e833506050bc60638621065e04643de82ff10820bc43068675121a23cc20087432d6a275a178c32f089e110433980c7065e) (ReplayFast.packedGroup 6 0x1141fb81610d5a4264b0988ab101a22a435486b318d207ac922804502c2113422083f70f1214e40ac819700ce09fc79941eb808a058422083fd07ee0fb41fd8c011c821ddc9798635300e380a0f4c1db07ee0fe4046994c802b01141fb81610d5a4264b0988ab101a22a435486b318d21fac00a41dd811a38da00ac04507ee07a400a81dd207d07a602281db07ee0fb40468ecf0c6a601c0efd7cf1d29005602281db089e11341fb83ed002a390431a98071c060d8c4c2815733e209f20eec045089a11041fb827f2a8e4914033966d02b2047429d8f471f52323425a897b2565047602283f7212500ae31a802b0cb9004e02283f700da058430b86ad21321aa435980f10026047412592a5008a0cdc2b8853f03b60fdc1fc810d009e68240ce81dd03e6212483b9085115a11bc24341dd87f20fecae0804502c21fbc3f5857103ba29244e6804507ee0fe483b903f081e0ad4535886d13e5077602281610f7a0fdc1fc81dd03be29344e89077210a40fc237840f090e0ad4ba0810e83bb01141fb83f91496273c83b903f081e0ad43ef41498b02424a08ec447089a01b402281610fc21f8c08e8567033a31a439087a325661f543ed83f70d5a426435486b303b2004c1fc824b0c6a41dc842903f08de052402b81dd21262c1ccc58fa9038a65320eec06d008a0584354844d08820ff41fc85330e1e12d431699172e7905261fb83f9008a41dc0b087e10e421ab484c86a918d209c412e945b03ba07a208ec3fb07f20474ae089990292259a0efc6ef046105264ba81e312e103c6078852d0292076c04f8045137905260ed80f10a5a024c036804502c20fdc1fc81490c2e1aa4ca68289049505260ef852d02920114078806d07ee425c0ed8093008a05842c783f70d5a1aa484c81e987ee0fe419b994d04961e5414e41df808a0fdc1fc907683bb113c98d4149827603c4022816103b6113400a81dd098a052410782030b2208540a8806d008a076c1fe83f700260fe4296809926aa015c39f920f132641da0a4c1dd01e207a402283f7212e01b4022816103b60fdc35986ad0d524264296824b0132024c81f804507ee0fe483b863508ce01141fb83ed081e38dc762814900b60a242a0848683bb03c40ef81dd03d30fdc022909483bf01b4022816103b60fec1fc87eb0fde1fd410184d51356292452594f31439077607883fb07f2077426a8a4083bb15cc0228161089a11041fb84cb2125052631a846f115622bc468867d0a8a152c49a80c281eb5f3c7c940f187ee011480040c782d6685a036c0c7008a03d407883f707f241dc009852d00ae01b40f540c7808a058406380f50fce1f7407883f707f241dc6448c8d0292076c227844d088e0d3c10a90010a5a013c0ef8e3701364b3c12790850c2e40fcca6873303ba4acc2c5856f060a1d7c84983af33160c94b48824a83bf0fdc02281db042a400408681610fce1f742b8844d0882111c0ef8f47318a0c1484a859526ca3ea40d191ea83bf0fdc02281db042a400408681610fce1f746448c8d0ae2113c226844703be424c0b585950ade093c30b819d0e6607bc95988470ebe25ec41a835326ee3ea20efc44d088264b207ac3f7008a42141fb8045018e076c07a82152002043407883f920ee15c40a481610f7a10942328a3914e2291c37994890912242c48691cd23f2129425485092c8605a42ca88b10a7e212caf081ee83bb0fdc1fc804520ee00b40ed8215200204342b8844d088242542ca91910f3903d607880c7029203d209dc3f7008a421207ac04502c21ef40ed8a3914e2291c4be813b0de65224244833b01ea243443491f90a7e12942548509018a07744ce40f187ee0fe40229077018e15c40b0844f07f6004c26a95c128de163c296824f210a400402b861708ca0914137903f1362121c457885b12fa077c98d82bc818f07fc22381e9008a058422683f7210a03c406387d30eea1adc2b29093212a15cc52b40f187ee011484281ff049e0fe4acf814902c21ef41fd8a711472295c3799489121624348e691f903ee291c26c95c10d6e0474078897d0fb20cec4cc96f483ef01140ed83f709125adc25289b10b02144480081f7133907fe0a481fe849f01141fb83f92ab617820ffc44d088214cc02283f71472295c0ff8a728497011463641ff8a1e424a0f5d847148d052602283f703d2323412783fb07ee07fc25f80c10a5a07ac284804502c21ef400992b30e821dd41258a73148e052402b89cb120e281437d826c829329cc021804502c21ef40ed85b1009e29c40a4897c84db0cac3b595752d59093e0f581ff008a0fdc6448c8d256605843ba844f27be0ef4127424b808a05841fd844707f2135426c81070f464a6a0ffc52d0e1e1c14125826d0c2d07ae1fb83fb15b607fc25c84bb0ee21c1411680c10dda180402281610f7a07aa14ec02d2c8908c619a872b12525a7a0eec20f0b2906660c98e8c82df00b4b1641498dde47c208ec3fb07f2158c26a411984721a6a04ed8f11eed011604e804481bf40940888f7681930ddc11340c78e3e1c04959409d81920fe4c4880c70026027402b834d0e0209a439e409d813a031c0ed844d07f6111c1fc96eb03f6048c2b584d9046103260638887008b02740ed801310860114103839100ad01161fc97c71086004c95280c7008a032438383fd07f6))) (q (ReplayFast.packedGroup 6 0x174427084b5081237ec24c8169185d1896328866b1c6d183eb3486f32f61146623283f1061214642c0860f0c4a1164a3e84270c4e18d4be9960511561bec29e92910ca21be435c808d12b11bee22c98c92f5a358a313c3090a32183c312842708b24a44bd68dd28c4b19442c0846507e2109c31286352fa6581433588ab0df614f430b808d0c4d189638095fd0ca202bc8238d930c4a02347d9818100d51c06853997b1b991beebe78fac8c1f183c22c842725224f74bd68dd08c1f2114213860f0e0265ec37d460f919a19ac84c45198a32109c22c92910e1914663848519225646b404684271b85146694888cd0c1e428a1e2c46507e20c2442283c5019e05c428c8c131cfe5f4c70781c5084e3484ba696690de70a7c00996588a330c240b880cf078a11941f885191cd25f4c21383090036174427480a90de6343a25ac02f09691bce1b193008a331604328848108ca0fc4422846f0cd65f4cb028c011c0622bc0e2850111a2109c68a974d05024c8c3ca856f2cd20a7c084965888df107c7204171878a3982067c3c5108a39843798427019e39f46098d211b5a11ba067c3090b0217449ee8e811a4636b401782691c5a102402b84b52c0a12640868df9115622c40b488c51046212c8ca81f50a32147c06784e502e11bce1e28427083e38fc71e96e11a290f1618483c50de6111422c87112bfa119432880af07e2426cbe995331f511c463798459078a1c266d68651015e424a379c3c506121bcc21387090e1b5eb46e147098de65eb437cc46507e2374cbe998c91ac91bce94886510de6109c84997ad08ca0fc46c997d331923562379d97300dd0f163798845078a1be2380d0ab32f2364237cc6f90dff4f7488b46f9a156326437c43c586120f142c28581212617448848b8122190f1621386ff0ba20f14b5c8dba8dff233484c46f38de665ec42284270df719ac5fc86f9810246b2307c0750c1e02ba379c8cd0cd51bc6191831d039a4a0a377c4830a1d1bb622a86c08d8b5634260464988fe13d493f845d09b219240ca8bdf29b51b0627a850e8d6f1174355c64b09b119d67ba88211fa519ae6d680ae8cc71504028465986460c740e698488c7b51d47cf46278b2a253a0f7c08d005e4b449498281033a0ae4b3181ee8c4b0fc42328581090e22ac27088b1109622a4460883502be5ffc0d181432fae5b521e2d5db08b2101c046802f259e014c9c582e1078a2ba42ca94a92485178623f84c70bc1188623f850f098e461a30cd5fd1a75185ebe78d588c2711fcab7927e8c1f36b477c4609aa4e38da301c6452d0918062d385fb88be5e222fbd0a11e9a3b2ca9b8fae8beb1264a3545e188fe55b48bf834c8bb7514c8e740fd811a03f22dbc0a7235916ce02f94c28b6311fc26343098612403a2d7c6a70ef653ba2cec57f2e9d162e391871f0c59149e0ce82810a4d162634e807f154d004e00986f88abb004c960425b8026096a2a7c0130cc515360098ac48a97004c97645238026148a2a4c0132749151e00993a68a8b004cc724109802604222a0c0132bb114c60098ffe81f3004c07c452f80265b42296c0132305136e00984da8a53004ca1a4525802651a2146c0130519148600992fe8a27004c7ca451180265692287c0132545142e009943089d7004c3a844d9802653a2263c0132909130e009941c8983004c8c244538026130a1e2c01322910d360098452802f004c00b4309878a0c241a68d710973174427444b5802609a402b85d12b4a1022254c63500b61194a9c95f524d637ac40540e3802617441349715081208b407183412bb1129e3d38594894b22a4b0a448986ba0a8c13c446fa84a0a52227d78720611136b709022888f004c01791c72f9a4bfa220c06b04c252cc207c375044d100648893e887fb529ca3a43fb80264a54b2882a52d310fe6327936c81eb139c07a43f789420fbc4628891114214749b4863329590fb6be6959c879f056446343c7894214621e2c42520450ef645483b1902e4b321c8c4fd240d0e0600991c72f9a0a84ace93a715210d66140980b11410d3620f900086934e849bb40818026471ca9f96b9010201f47ff80170eba0d0e24a961c867b004c93e84550906101c20285c50a4a1484c9b433997b64e7219bc88d314a5fea19ac42b20450cbe27a93aa86274a5c6474309884e403a182c19d038a4ea47c942ff82ee0d8cbc842e7876a1a548e542e1847618648ef42d3812a3b12168c1ad08ea0594a1b42bd8e1e4bc214ec4e722a509c60ca826d89f6054212ec59515d5093eb0d84352a95092e24c840882a3004c05a8151109e4e940ea42319f863d8c76f90e3280e395206ac7c30f8e2bfa067c0d5000a033a0ffd4cb248d07dea6381fc83e74a7405241eb80261d64cca87b683d311542409a0283b72d4c8ef8b5682c3016c2859552827713d41d8411d82ba4f6cc5540f1b3d62002036c03b2a0a11f4140986f083901168be83d0802b0f844004013849e14b402283f70026425403680f100260fe402281610c2e1aa448183f70d5a426422783ed002a41d4840857b090e18d445498072a663e9200ac0f10c2e04ec02283f700da058435690990d5231a40ed83fd07da0fec2bd9613115622a44068817318e005449a811d09c214f4aa98c9f1d9e1ddc0468a5b1c82195cb36411d80da00540f4811d00da) (q (ReplayFast.packedGroup 6 0x3bdc39384a92de63bf4782936b1e0d07a613f8067101a22ac2438309108a584c1838455080a3bb467581e9221d0c1e2c091068553107c81f841f060e0aa438086ff019e1034398827f07623d1c1e894c11016205cc2994a287630c24c8a816707023d4217fc2ff06110c1e20f8307104e1fd219bc01f1e8d0c1e154841f0dfe103418481671e8d0aa620f903f0e021bfc1548731083e426c38086ff04fe019c1d882a9883e40fc20f87f5104e1c0423286ff083e1fdc3fa840d06123d1c762801f04fe019c40688ab090e203c412881310b615b4134802f24b20aa4a3685a728c6005a154c269005e015c13f8067101a22acc8584870af6211484d8c8d212a4274154888d0d520c1c19b47f78fea107c3fb882798d63b123fbc41f0e021bfc232840d061240fc13f96d921251c063fb84b90e01208604f97da903b537434e4805a4f20f42380c7f727ba1c021d8c3b11015200e4bd93752ec11fde20f90992dc21fd620f8425212d1fce09292ee8fe367fc99347ef88b65c723f6c88b2ec225ecbf447e98966153464147e789ee58723f1c2fb0c9609ecb3482772c4a0d74ace8547264a20dc07c810b8212042a3f0c64f2ea265c400b47df85025ec470445ab8ece16ac32d47db805e5fb400b97a9254d1f562b998768fa722a4b7947b7a996585237fc7b7019e107c71b842709721bfa1b3c17706ce054a3dbc0cf0f5f109473247a58b965c6a3cecc9b0c870ddca9f43bd8c860ef23c7cdbd012a3bc21f3c7a10fee1ff41f3873c8ee71a94af247718b2211540bc84fb29be14e425587750bce1baa3b7c80b2cd91db6137809f31711dae0ce935c8ebf5e647e9475b8afe316a3acd61f1fa51b1636294728ea30254776474f89f6132a3a6c53d2ea5129602d937309491d2e2138d7e8e9315e46df47418f4649ba1b5c7af06d51ceeb0f83d08e6716040b5974e8e6318d413f805b08ca00b494c8289246e206440e96312c9a203491a80c310b6121c033980d0e960aecb3087c10dee4c4a397c71309791cb6435910e8e5711946dc8db52de636fc35496f31b7e5854be18db68d370004a9c441188fe00b440b889900f2528c140819d0d36104499047298b0a316a393c57308ca586a38ac7a70c96149a388d2e72f391c369cb8c9c8e13139c90f80688a4f00b440b889900f2149ca51424b8afe121c45588ed2592169c12546ff9a36033ead480ce8297471ca9f814b06d2005c01982ac819f018420680cf2cca1bfc2374701884a445a37fc061081a1bfc31e80cf884a033a37fd2912ac11bee27085732c72585237cc7a3265d1bce02084ca8cd703ac03746498b020c2231ec0990d0d189e04786868c4b11640c680728883026c2204401805a1002310c58d0c9105d60ba928887f75ef4bf882fb088a589413b827b07f650b22fbc0af1ddd14662b98eea88df109cc9543fd815e34c21dec4ff0699077ea53807283335f3c74d417189026492067c0cf02e206640ef84b91cc9077e067817103bd07be1db94ae83bf107c71b4199819e64840b8c1df061205c41de858108ca121a0b8d3170612077c232817108b24a442c08199107222b42434199a52e192c13d807306a606640c0935b1d3d05c618481df02e2211420f83fd03de326407e8eca83df160423281ef090d0ff6213841f252e34ba0f7c1ef252e3ac20f7c269115620d4462858108ca0fc4b2883fd02be139c2d9851b0c66195c0f792bd1d0d07be458884b115e216c24181ee87fb4a5c74a83818c9654ca0efc309108a077c016846f08b24a448a595db0b8a176467e99990c42448a0efc1df25220e020efc84503bd0e0694b8ef683bf107c2138ec7192203f46c6417183be1bfc0ef866b03be0c240b8807508ca211422f8831083e0e04c6485f6870332641c041dfa5224efc28c4171a52e077c0b893dd1e05077e94b8171083e3b2a0b8d3bf1ddd033e18480cf02e2077c1fe8de10c4a39a42c096051152205c8b28281005a662c03b8e2729ce18f2312c3fd1cde174421384e91a390ff61fe86250c4e39a231ed7b11c1d189e2c096051152205c8b28281005a01dcbd8841f1c05189620f8e3887fb107c6ed41df8612077c1fe84590c4a00b488380770c4e662c37998c90c791bce22c98c90de5189e22c98c91fcd189622c846507e23c1477b97d331923a7a1fec62733921604312998b2c0a22a440b916505021be41fe841f20891be620f84271b211bce2138d648c4f11941f88f051dee5f4cbe78e9e83bf0c2494881df005a11bc2c080770c4e662cb0288a9102e4594140841f0de60ff4be78f968de75f3c2138d588c4f107c84d44b5afee4592237c41f2125077e774846f08ca0fc4be9841f03bd11be20f8ece82e3033c0b8846f096a4f7473e44b586124f747408e711bca662ca738e2c88df033c0b884b508de37f225ac41f1c7d11be0678171061239846f096e1014211bccc597a1084e344a0b8c30902e212d494893dd22723c0ccc590730d0e026c2138dd0896b05c4948910682e312d40b886270cd7107c8554627861218944189527083e3b2ccc590448c4b107c856417182e2146620f9098896b67248848171adc205c21e2c66d0efe50220b8d1ad29a2029a067c46507e20c2442283c50a3205c40678625084e12d4be98627182634843078e0e8c4f17442748d1a896b160473f8e791a4a) (ReplayFast.packedGroup 6 0x236e6a08d6b2922355a46bd7cf1f4923368698fbf32ae3d6a464c43120bd22fe832857f20b522f6931857315c922e62c09812916f06d497d48ad8f7a164a44cd3ed27e1221e01d950527de02a2441c0a9010921f6a958d3e90ef563c2c948758ac61072438c5811c3121be262855090bb11ac40b88c12af255fa042c85d010921b6a888e6490d7438c76f99a71f8521a62c08ee890cf544482f4865801650da431d4d3293e202a16ec2dd22ea1fe242fc1a923d5215e235904d32323e6228fc4a10a3e50a2429d55b2f8e41f2428c42b20bd21369b488c9078d211e77092151d15210e250953c90830a04a0f483f82ca3e6a41ec281033a55fa416c579218120ae2b984e125d25852413d61521812086233846b1db1047e17d8189023e55923fac54906491d6e99287f48d4b1a943c399e282e7049497e8173270206dc36b451fae76147a1a4c471005a0d22200c40124ee00149ec41178352045a206d0892aee24aa1fbc3f7081a18fc3ad85d731951036410840d2f8d2086ce183f69007332cca047f7838624623adc0452109160e1e0858303e11d2e2ba8e5e8e4f007c0b393d5287516dea2e94d31f250d260cf8348884f32dc2db43f7a7ba01148708727008a0fdc21390850c7e01148e395330502459440c880d2a5e3f0a1fbc727008a1d2c842924d02b2117c238805d008a4a54140869122ca14c440c84df07ee52947b1474b88be53bc926863f341d1cc61e08583171d1cae1e092c48e4f01149838ede8dff02dc05a85068b9f66e41a645bfa3b654fa2aec7d729d91536c0c80168953005c249c495017d109e0228e54884b14b42ae99f687634b64a9942ff8c8a589a09cc54d2b4501162138139008a200c6da813909520bfc2df80450dfe0ec43a587311b790ec609c804507621cac2e8864708122fac5f7864f26e90ec61d881390ba2101c22282ff008a1bfc212849310151096a988d4887630bfc2df8425008a1bfc232840d1a9e360c00f87272a6209fc3ad95391b92202cc8f8dd50ae20ec418444a9a9ce1caa17fc1390fee0bfc0228139100636d217fc1390e56539c09c872b0ba2101c2228443008a200c2e785bf0dfe11941f8840d1042204c405880d0ada22ac41384a91a5a3614bff991f05fe355a254c5bf0dfe0fc402281391006173c39585d1080e1114410880b102615b440688ab104e007c13f84a91b79209e6a98d4102c25812410d5311a8209fc0338165315d200ec9995608b9f04e42e787f78d861cae02295608b9f4c5c2df80450dfe173c4558425008a1cac69845cf901a173c00f95312bea36022e7d2971a5116fe09c93dd008a36ea237c281294d0b4e1578bf305f6200c2e2822e84970f7414996e9311261f413b825f08964f1a0f4cd37260e374a09cc04508dd033e2e59750808b092c09c81e904c2565c16981e902720abc66f86ff083e098420680cf0612027c8b192b732ba3d1c64680452649033e169813903d20abc66f86ff083e033c0ec81671552645461993270c9e59742df85cf31590b4e0f481390dfe107c130840d0fee0c243a882812b2e0b4c8b28819101a5bf47a342d383d2107c16947f783d204e4a7387f703d204e437f841f04c21194410801f248a50e4405880d102e22ac8b2990b05026284bd88fb490434c9c2e785bf04c259a432796e9055e337c61993250dd6005c05e80bb1e1e0c940cf828f11aa6284c858f528fef07a409c94e703d204e41578cdf0dfe107c04a826108ca3a1c6109245101a22acc858ed131424c9cb74864f2cd20a3c2df85cf264a0c9437587f58176005a09cc24b084a07a41578cdf081a04e4184809f310e4adc67598b68ea309844104709add259a4bd88013269104e638484250dfe04e47ba801f28723f4a09cc1e92cd2193cb7493270fea0abc66f86ff02725ec43a8828127c649123a8cc451e364db499280bd002d1c26212875103d1092ec5981e9849609a4b2881e88497092c384471585f60624073424b83d2573c1254307816a4b5c401424b8496107c0f48425220e46f484b424b8dfe1c0413f81e908ca1034b6c8309024a092c0ac81650fea2ed4183802d0e6212d617d96512ea24bbc32780ef048a171442b937505024a5462e4307881a119437f870104fe5b64184824b02b21fd40b282a9976a049417d975125de193c07785c526ea5d7c60b424b881a119437f870104fe5b64184841f00ce1094405880d2ebe425c77688ab04961cc42439615223644642b88715221d07a615484b9060e31c40f482a90dfe12d40b683d10fee49f4a99965d017a109463b92d88fef109483444b59e720c1e15484b90dfe1c0413f81e90552209c18387f707a25304405881709690c1e37f870104fe1fdc1e894c110262034212856d11560c1a413c1e90dfe103418481670fef10947ba41e983d212e415441e983d21c26212905e83d30aa425c86ff0e0209fc033880b102e07a48b282810e62109494a911887634dac40b94a3033a459414086ff08ca1c241d8891f0f4e149e228852687630ec47f047099fd20ec6325870883d30aa425c870108ca1bfc13f8425081a3dd40f483b1265a3bb46738ceb0b4e0534cdd911887631bfc1d88eec860f1c0423284870ae21bfc13f830708aa13ec99681792ddd0c1e38086ff060e0ec60178093299e441c393910e860f1bfc00f827f08ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2241b986690cce175423d863f020a09cc39e81ef192e4c5c92983ea83df00d493486690cce117c22185d508f6243c9ee85a503de0a5c2278225002e0e1421280b7016658741b097ea889f11ec01a8051089e5944098444f89a6575214bc66708be110c23d863f014a16243d6961d099a606ca2d856683df11ec01a890f04c20b5c0f7829709a661b41084425871a0e1425d974503362a9caf591d2820b00d4934844308f6243c35287f7020a46643d6961d099a606c2b3915f047206f4bf5832507b20d42062d6510189035e09180d72c4a457a062c4bb07c201441068425173a2c4459a80c51ef5109625d8b9d15b22ea4588851531ed104e5d3892b17510dce044803508f65ee21a2cb8f16e20adc5a74273acd2022208cd11b08564272044c11901124c5c1648272862318fcab6866d0f1a56ca08cd805011318fc044811928f211ecc7a844e82330464044847b0c7e199c33494792ada0c4464b8373068a62121b9c11907b20f6c2cd431188f618fc333956d28f219a4221811901120c441a2988512161ec42b7434588f618fcab68559099a0d1434e961d075a2452188c63f2a660bd498b830d0cd20c441b98667094e48f41c6845f2ca2066a1b9c3110b360462188c66905ea0e341c28667088617542eb81190112169423d863f02ee07e40c484bb062215bc9a191d30022125a188c47b0ab2499c34b8413002d046698b80890b4a18fc08c83110cde19cc634878d0ef660141b986eb064209ce139822a86e713f499b43118232563c98b808928f21094188837307d60c741d4820112310dce044811928f21784188847b31ea0dca212c4a9011204642949479084a1964283c63f089d12a665b85d50bae169c08c958f262e0224a3c83110e72178421280a306e60c843908273127e594416c8d0b085632821b9c2010fee0dca212d79308490c4631f8311089f4cdc100c4fd30890466100931728f202249408443023260141b996a50455046698b820128f2022494084430b4a11ec31f866d0f1a1dec37584cd0ace242c22781190455113e100980486e711eca2083450ace21d42b2434589a62432163d1e30abe08a211cc2f50fe908060449479020a4a043d6961d099a11ec8e3869508290416940844308f61594266814481ab0dcca9f40899286563c2c98943058e141c06a958f0112529465b84270be612a2044c2c701aa250cac7847b0c7e51e404486730ef60df4556823904510226163947901aa11ec31f80890cca0df449a4089858e51e44a1850701aa563c23d94ef020a00ec04485f311050226bc9803b08f60f64044820111ce4c0a082c9432b1e03542ea9519058e51e4283847b0c7e028c08281cf0a9e4fc4a8086ff089e0c0417d822704730d1411c444f92262a1422790fc8dff5404a8c8677151e07ac180836f0eba1bfc49b41eb95e22b0c0a7869e820b0b1c05189432b1e03542ea95190bae51e4283847b0c7e0f341ec854f03d608e4b288903122604140a7454f81aa0dc4a9f42c781aa250cac785a508f618fc15786a70b5e4f0cb4683dd1fee55b455685d506fe0df444c86eb0d3a4934163854f1789035606a894310ed12566c793531c7503564a193170a0e18fc06a84948dbb113cc9f901c81ab250c28380d52b1e175c48145078c7e54ca06ad317128618fc06a84958cde19cc634877b27e2141c36e8491092924fe5669899222a1f445804495a68608bc01e822b05ea5a94925448d8afa15d480a40d58bae4c5c4a1847b059263d406a877b1c2a58749f8849509221234ae28427127e0beca55965081ab4c5c4a1958f29de253ca5282fb071a0e140c491db01525c3406a494fa62e253c4a980a7235a066c1808a97151e1f3c545494f92a632dc4a749538076249cae2494f8bae24fa4a6c5852f0e15e4814494992922cd24a5ce071cae37ccaae8dde92932ce43e88b2c9207240c8818db3085e4242082c949020a0f44be58f64929325242bf85791c16479c7c24949954a384c1e88f1e84735a941878273229e08e4350494595c615ecbfa494388ae5fe24a0caf915fa1efc57d493f961a0e6c7a28ec31c6a362484499a51f4d24f65d58ba90f862e3a49dc109082d0d0e23d8035121e4f4c00b834327e1124e00b849327e124e623d8035121e015c9a181092fd517862ea85a50c7e1782253c801094e1fe2296c47b006a243c9e98898895300ec254852c926f039c16491af044d24d611396a5068a04622a7c0b701da12342a7492b8f7e2eaa229c03508f61a24229841c8f8f2b3c57c87c715f91f3657d8af90f9a2b3a494d343124f499c00b4923a4ce4d0a481c903215e10b46ea40d595aa03545698ad0922f11ec26684fd083a1a242b7491589fe602243ac47b0d1221d2489ca97167e2a3a488cb9517262eb43e18b90921f1c94bc246f596162d7c5bb8b6f0dea47c23d0c8010f424f82486c2c906490466187811904e5242e1db83b30d3904668a781188e971c2c8eb42d99cbe43d47b7942921210a6e72b874b1cb107be353847b05360b640f79302920f1e9c2c787fe91d32eac5d387c7171d0b6616c88e904c20282482c32528825c1420b4903886210ac6ca48f384be510400b48e98d4e0a6c47448ed816a663c07648e9a95e0eac16b42d98d4e0a6ca5783ab05b1113ebb6844e91cf1a2c20c48e38f1a1baa46ed4911ab5) (q (ReplayFast.packedGroup 6 0xc7600c80211b110c2e9db84350b390bfe4a58e5885870bfc16183dd2c42240a161c089018a47ec1ee91c70c8a620418582c30f8d0c2e322988123b2089a16cc4352bc65e34ce098fc85835d3c1e882659f06059478e425f8afe15e484f40c5abe20312112d1c7029f182ccdf40d78f721ecc18586d10e710316062822506420c74044814f01ad0896062866d0baa0224160845b2d020644c6d875728165b2411283cd07ba097c13283ae844b19b4044962f071a46ec11283ea8583022416c83430582471a1d5c0b30e290d0e14b82d9818a053c12f866d01120b641128255070a50b48e342d9ac0232dc062825f0cda175c2d380890ca21ee41a191bb2ca20eac38082d88687097c33685d52cd21ce212fc3430cd9053e33685d707ba588441840c5996e5cc4c7a80c481af0ab48e340c5af2a5cc4260866d0baa170c2eb97310112097c227951907b2607c1e694410c82164c0a780d7018a450400b96cf2fd5053e051814f1205113e12f866d0baa170c2eb973101121cdc3208593175e41944818035068a4504c18801684bf19b42ea85c32e6202241ee98d10f72097c16b87372a3646ec1f5cb572235097e12f914131de0424cef41058b960c9498a974a81134c1c04440d5889e0fac1e88f588113022406a81048b0f1124cb7434982be0d222b7d3790fd9076e2ff81da888f144c2234081a8f20202182c1c10609133ea3084ce87ef1b8c1fb42c7a3320b1a2b2c7bd1299157e390874a8abb14fc91042bd8e4a0af2108c47904210536289814c88cb13f4a2a439388ca2082160c2c10725156623996368a9f119c2c3453788d21a0a296d9cd258d14a6011943c8a2b0174439450788aa680a267c1970f150bae175883687ef1b64ccf43a988d25f4a19cc3a927f9096ea3c825a862301747b94089a7ba0ea4b70808885fb09a4aab932522be02948b14229a1963eec93b8ed6820b04141d4408987524efc98b80a30c8e172c351865117ba18fcaf898cb0ee653849e5956d06220bf41149751075202243518b5b0ca20fdc5ee84bb06724c543d887c721910ce605d84ce84534fd48bb826704510bf61d486a30b960fdc0448773277e4c5c051833905fa16fc3e343eb889e05941e88f1086730ea435195f10b961dcc9e583390c3e0faa19cc6a30c7e0ce21f5c3a90d46172caf8864304510ebe2499171075d0ea61f58507075208ba283c63f31011346132961c8953029457544a7845a0374397449786124032100c20106990996132875b2fd5124e02a94b9264912368248eb310ae3fba227ce491be2058c70243eb87ee02241d4863f0ce6115c1d243af98c2555a1d5d0d11ca6420ca148f60875302242eb83f7074b214cbe3907486e766747ad43438bae20c217ed0bd1b4a10b4841408981120bf4a3c847b0bd64e74351863f235255b42e5834304221e9c98a862906c34fd411643438d4611ec31f85eb23524e74ab685cb26961694a76855d2af61f64c2c87a104ce4c5426899de85fb0224082c6a32be1022608293d30111083610682190a71022623d8105006a243c044845b0b4a18fc3bc933709f213dcb0e867285e715e4155d095051b10ac88741eb8f0a5c5a082c0890c7e632c2eb97f88113169423d863f011200d448781050ee65e7c0f583730b360aacbef822b04c20fac1d583a9192e0a34ba4891711c50aae3b9859b2f3e11ec01a890f0b4a0aac3d8828d05e61bac266965485e70bf43c68385075e5d22155c7730b3608ac132979f159611ec01a890f0b4a0c94269821105561e343bd844f0dd50aaebab99910cd90a3631f877b06c22452105c4d3082d07ae2d2808908f600d4487810504165d440f5420baf3e05dc11782fd27da0a341af81b702a507be54a801683d7022401a8928820b022408282f303de0224082958f08f618fc10581eb04c20994d0a83eb07561a8401a84db082d07ae082958f03de114c2ea820b2a32165c044847b0c7e19dc1a1831b06160f2c1d283ab0752325c1558665091a529405281ea891b00d4098805688a71b744a6848d1f22405a1ebc11731ba3a9a1a8c3511d9240140cf8fac86a3045c75281a31d290d0e04481052b1e082c0f783432cd20faa1a1c1052b1e0224c5e86410baa082c0f785970b4a14b423d8035121e4f7431f86a72a4e0f5c2d7968d155a0dfcb48890506022cd2105c10501120d0c1058350868702240828342889f02ec8d043438b4a1754296803508f6089c17d893b092507be044810503de0bcea3c847b006a243c283420b8ef60d0a0f7c1052b1e175404481ef0e72082c2c9844f2b1e0a5c229958f0c82089422786650cee0bcc1c5820d03d5113e31f842581aa19c214bd9db044d082e082958f0b26082c08280890cca0a5c1a8c225070a0bce9f8875d06850a5e33281052b1e022432085d503de1ce422989112b1e4fc426f966527ba089c17d8f7b1cd64434ce0909c84e711ec01a890f0592457c02b420b820a18fc338877b068602220f7d19903dd04162ea847b011200d4487863f0886199c334926906e6041410592b50b361e9cb4882730e7a129c64b82f3127109ce04481050cce19a401a92690416166c18583db094e0d3c49c420b88f600d4487863f0416325c06b821900a5082e01a8273044a0e34105820f00a509ce01a8055006a14da0f7c26505ea0f640958350820b) (ReplayFast.packedGroup 6 0x583c853909f1f5a220402f84e714aa0b8ea7188ab03f90696b0f81a4858705acaa2918b0a3d07c60f4804d2041069604481e9009a06943de859708a607c484490ed1cb25dd40b5802105861ef4044981f166a0dfc33684130e06168ca8c42c381120b0c0b58b8f0f864eda0f8d11303e20b5c7368e0d2902378c04a842d1a3d0b5e01081f702d63f6a0f8ce3b213e3eb40b5948103ee3b2400c80951b1d06963de84531c3a40dc80b9029200a3e4c010846905350136b8c804c812313142ee841a809b013404881e90f7a165c0f8808905ae06943cb857d0c8e2eaa0d2c57d011243cc82c84e105c639740b581a5338255143b08f6d102221249c485831f960674bca98c085c7138404494a51eda05a4300884c85af15f43de903d211e0f043cb862883e307a43de8597012215f4026808905861e5c879908f03e23974a93849483e313843cb857d004205ac59a82d71dca02546d894d533824edc4088f6d0f8621240be81f103463f2a16bc4e1334e67047e5817d1ed90b0e3de862917560eec8fd96a1175e679c16b42c1af9e0f5a0d2c0212bd902460f49013009b07a43de8089058601340f487bd034a024416083c1009a117c157857903d21ef4044859714a629545c794a50be60b8cb0988ab118a5f3c8828b4703463f7c9dc8f1c85c7119c2bc90a51ea21384b79816933f90b06160879703d201342bc87bd011216641714379915e22a446888c10ab10b8e22f87bd05c50b060f4804d0af21ef4044900905820694044859715d602341bc42c188ce15e43de81a501123abc02e902f09c2117ca52924d079e3cc2026d71901220abc2bc81e90f7a02242cb84a9009a584c1608aeb11561e5c054880d118a0efc1fb8e73277237ec60a844687ef011492295451f064b9422343bf9c82429464f9531088e3d42026c5790612013411b9604809b15e4710804d16e10e3e3de81a58b320692161c7970b320b062bc87bd05810246b8c8090834b116c8a34091834a15e40f487bd0112165c1618091077e0e3c26e8e2e877f15e43de838f077d02462bc87bd0122388c823845f0f2e0b8e3ab8baa812315e43de838f01223902161c5790f7a0b0c171838f8f2e0b02171c57905c641b47178ebf1ff606a41c742e387ee15e42d2952708ce10b417145a588ce15e424388a9102e29545298e731bce52043a681a92afe384431996f887ef3884a938378858715e442287bd05861e5c5d587b90f665a841db86d1168e0fdc1a844dd88be5eb42168d84877f15e4734809181222baa1c7d4a5059a3d04c2a8fa285c734946e38d3b08be529402e8d5302d21782161c4670af23b3c72090a52012411c0d495271b264d1c40d884922ce52947a8423788fa00ec3cb84670af222a432c961911820a042ee93032a9e10720d2d7190af207a43de80890b2e0b0c3cb8bab0c521ee49e7981f0f6647ecb50831b06320e3c1db8b8d175e1b8c3708ba9170a2d1c17180d70b4a4c0c18484dd0bfa0efc0d281a317422e94b51871d046e21e22d2c57900c25de425442c38586022484d9063012a1256044989286f310b46bd42c383d21ef42cb80610af202241bc84a90042119c2bc8089083e1254ba7816b0586433a24ac2c306110de623390091d9e4294b0a81a902d62352161c42d0042442c3c7902704bf05ac79088630ec25cc20f4d7192c3e07a4321825f211243b47e2977521da0b0c3de80890c8a12243dc8c631cb20594a9f837915fa2a4c3e48371159d0de6a9f835319ae335403e952f24323d9a161cc631cb20594a9f835305864d647b3818915250b0e66b8cd500fa67047b3425f83d2190c6318e630c86318c0f4808904be0b0c3de864108d20084b02974f11560f444068379085a5d7c6db43799efa54bc78c42c38f7a02248938fe50afe139c0b299c11f1206242c98b3484bf583c853825f213e3eb48ac961b02ca22ac7a5880d031212540498a9285370594ba741e9ae320de42d281e90c86318c3de829b0f2e0b0a1bcc1e90b4a190cb0f87970f7a0224332864509121ee4a9f866f167a0de4334466f999e334c1e8866f1ec919963cb87bd011215d4322947909121ee45d58665167a05941e88c510ce10de61b8837917361f3c5e046719e2619be03e8afc8cd32eac332c20f15f90b0e044864509121ee4161465988fa00ec2bc84730f2e22bc454961911a223042ee932b083a10ec43745a58f7a02242d2845b0eae16940f485790f2e2eac0ec8afd0432080c10a820f16962c5459e80f30f221e5c3de8bc123764fd447f8b8a8107024c3dc96a1037e020a2d2c1e90af21e5c3de80890b260b063148bab077647eca908bae83d307a42d2407da38e193cba8807d002e02dcb0e41e9ae320224321857908ce19646318e69085a008403a986905825d4421585cb2ebe07a232cc6592e32429232ccc631c82121c455880d008a420423e803b193e19445ee961b1ea20bec32c8d9301264984947962524811966c69961f1f65191e3dc96a12dc9190e3de863f8ca22f7406246299756607c5c745e189c2231a2dfc42d1a3516be71892868b4b02248744589ab6e234caa142c38b262eaa064c60716ed03160628089058654fc8e383ad337e0322227c04510590fae47483eb0fa21f245df43eb91d22e6c3e28b96875f6614be3434382ee639a0a9c17702a50b0e161879d0189))) (q (ReplayFast.packedGroup 6 0xd1c11885d1081216f4c99867f1a32397472b84730c6a1384bdb80a31bbe25644ad9363270d0976054825c8cff369cbdb867e8db311f4bc9982d2a1e33042f485dd007651b4cc185a705025a549e8961704111b4640588171026234442d86828cff4d1440588171026234442d868327361c943748af5269a0a049fc8ede81cf46fc073455d8c6a256c9b942319caa0d1c25c855d1b4e08c48588455268a202c8ae88130ada0fc487585910cfe18d4aa6977d0ec25c8c7e1467f998e332c93e85d126a243a419e867e846312e46d39345101642c42e8834721c25d4402d84e1304643a4b63863322ba4a5ca9982308d4f16440c883e10f125b2c1118801069e04ca2aec4b9068e02a480986a7237a16542ae8aea8d4f04bcc9985950aba2a04352d8291b4d114e2298aea8d0733146648edf046a43a230fc03522ea187cce784068cff43ac66582310ee243a2200c165080119a62ae90128be70cf433c4347a1c60d1c33f86a487ef4b2c9b743478d06438c1fb8347008a4304254c03523424f4c91f93432efe105c391843f0896101c202859f0bb25bec8cd93cd091e1baccc2827d063e0db409280be87ef0d1c87183f7095240cc2159004895319a41fb90e30d4a12a4ad4842b1d92427cbe794811f590fde8718669068e0fdc35380a70be617f2353c0452f76430234ac035124d0fde1fb8459080e101401a884519c61a52352c347221d1a8ebe78fe08d2b468491f848f08364d0c8cd986a8cd319a4341d0e3068e0aaa334d0e3068e19a4887867f886236da334d0e3008a19a48608679af7602941e7845509ba4cb2334c0450cd201d405283cf218219c601a93ad237a19beaf793428cd3011477590c10906571426d92708ccb46fc2044347868e4172323d1130c863baa1e3c4552b32132c1f0962b30590d1e32383c7068e438c28f809932fa0fda32cd23f0cfd191e94883c68b7b17ac23d9969273516665eb914b2bb657142de813705790f1e88883c70a3e166487197b71dd6398c321827f222617ac23d88b52736559cc7a80250dd22bd4126934d050256745aa873532250f1e88890e3068e16649c983c70c8e3baa321c113048a190a323d51104d2444c7318643851209fc47585a70c56177408788f511f6203440f92c2878f02bc049950524465e4c64982a3053e61021a3d05d068e56a41e345f3a92e073cb418aa08b330fdc8714347a1c6166430090e3078e16641a385f28c530a2408743478b2a22f41349985068a0d1cb2885408c03029c2fec595117a2baa2f9c309008a432c76c85e1a9025f3c7de4599815e166484a45a5811a1a322ccd291078d125623e95db229600ec20c85e92b8a0af4cd58136878f417487183c7226a2a7c73d8d051a0e40e402290d7092a3c0423596d9225264cc8548921085a204c4058dcf10b6234440b9511046a44da24ac3c721c6011486b90391cf62a7c057803b215222d489b84692db244a424a858381522ada1e3c3c722211566203951109bb64ec20243c7a1c60f1c25480a509ba65f428fd88d21291376022989520f512a60579094878f64cc1e34495908a0fdc22a84050956101c2e699ed2f2611f4212d2d92a1d0fde02290c0878f438c1e790e307ee01140548845078e1094bc9847d0076571466092232b7e17bc08397470e6a174498a8630884b22cc18490cb2db6392a1e3c26b078d0fde8719393078d0f3e2ca88bd09510f1e18480452196392c324827f02d659b4b6c8813086a10dc2b695552a9108d613f8635051211dc475811322f6497494c949b2cc21a0411a960900520e8c9e443c182222a0a1dfc0d3105214721c7c78908aa0f84265959b0b2213e427b880126da0dfeb45916d04590dee020850e86e3028c55b42d984fe2ada16bc81f06210b36010827f1b2e57d2132c64b04f507d65ab90e483e7115c203993b27ad06968dd82191281035e3de8ba901ae06943df8855174d07c62cc80d78f7a2eacc0f91fb01ad06963de893d01af035c5d7408b811609946fd408b87a239cc0b18e10809b1ef40f4804d034a01f40459089202e41541e0838f202e114c2cb90ed171e52947b38169166a06041bf97750cda169c426408bae3207c403e81a5009a07a43de80890b2e5f3c0f9858508be5294529846901160f045c786450849022e3288f9d2086419c55a808b1e7907ce22f90a7224e0f3cbd682cd1dfe52047f2408b89ce231a03ed719009a01f472c81e9202e069482a83c1011243ec84487bd08a6165c8768629171e05acaa28799166a20441bf837b06e221241618ba917122e34b5781f480fb5c64b0f81e9034a1ef42cb81f10b0a0224026808b09522954234884500fa0b5c7158e6d182238341e0873122b2057c0228aeb0c5217cc4558b351c9602a488285b303360dfc23e81f30c6619e433684892492466c5d2407d9c76325484f991f15d601f47a5408b8f7a165c2c28845214e41c473c8d03224e0084398841f02d612a457585f321aa5d3c215847d007602a488282d92262022c151924885c700840fb41a5ae3201340f487bd0112114c2cb81a503e20b8c84490ed077e517c7b3816903022cd21dfd5271b565dd47e283bf294a3d9a1dfc15f078e20a49f242e3859a5294a93845f077e0f3c52983f705c6057c0b48f1887ef10b46e042e388d20fbc171842d2f1d0f3e2168dcc877f) (q (ReplayFast.packedGroup 6 0x5272043c229326603b4025811b04520d1c0548467045a021c24388a9102e40946dd96cd1ddd021e93e845508fa00ec91195bf002e021c2a492db30325e92116c57b204903b61149933023608a4076911e845308a49c9822c84bb15cc2bd902c845b046c884804b045a08a412e834685df5e9c9a1425d89c215cc01a84672c2a22a446083cf11fa19e2116c4a90453012c1a38467023608a424388ab118a08b4bdb80a32212256c4ac874d0bfe0ffc2e88af3081216d424c88df0faa24943a286f70ed108b6114804b02360d1c11680a305de0f3c23384871152230412e42ef9b8a10c4895425d84ba0f8456781d908ce138418381891526030417d8abf06520bbc43088852ad253fc2aa43079cce586c6a884311f15097689d84311bad08b6114825d00765e4c08d8bdd0fc208b2114c04b02360d1c2b991088237046cad4811b09aa0d1c025830708b218f41848595117a2bac046807302b2584c45588c5115201145298a5508b263241d882288a7b1b3c48e44d5823656a408d8307090b11642028231080e1c3c8d0807301b612f2183c11b25220c1a1f3c045217d0f062b990be860f0d1c025811b060e116431283c10611000e00180070e990f06b0988ab106a0114c6497bd078223746a243c1808a10c446643b187621d32183c11b2f760c1c64743b1a8f62dc40ac8484860f189408dc04b060e046c19d423f8b2a294c52a9552823708fc183811b00960ec41e080a5079e19c433c43c1908a5e4c2f98e6087631424bdd83ce860f012c022811b047e0d1c23383c1061215ecb09953911560004002801f106a66643a38307079e3a24bf78e96860f0c24b0988ab101a09fc033883508ce15eca9c80050e8e007cb6c8045108a00bc183845524fa1f6c00b83e7320e169c205935109563c9461c83b087cf3d7c05a8fc0860f32d47ac83071f750f0613f811b0782029455b43c1847e012c08d87db0cf1046e1a3804b047e0f0408d833b808a391a154d9290cc909066f085151cd1046e1e084b908ce0f9c24388ab2a72007c13f880d00ce056491a804307fe0904154812526a212cc6b085a701de1354330968b0ec22dac5bb8b0b16de2acc19d811a855301147ab424187ce011485f827f08ce121c455880d00ce0564a9c8007003e0904000805b09c20594a5b8bb5024a12d41544241808a016c7ac80d5048214f21f3c04504fe15c42b990c9195a32c485f845524fa64cc8dc8f572982204c2b6932d080a169c255866128da4db43b083e7218d0f069c984a8847f012c11f85e31a36386405485fd237a04bc1e08df48bc708fc1a64599a37a35222c1c57b1ae1153e00c9538849b17742a7423f847e39ac025823f008a0d1c6df90c904fe119c9a280190b06204ca9c856d11a2190467c8cf70b323bcc321912115ea09322ccccf70db209ac89045838862446a1c7d5c5309e4c0a1b8d54d0ec214b211fc23f00960d1c02283711c8e01146cc8467003254e42b981ec86e31744c9997b70812028c2de895b12b20b64170ce611cd218d43a642b58ae636d211fc04b047e0114aaf90c2847f03b40258347047e15c415a99231a350ad623384871156203413f92871b6a119c24388ab101a09fc03395f5000e4a1c02d81650a7a357c120c6332a6508fe0258347047e15cc57597bb014508fe5878db4846300d4c1a41f58b2206441f080152b3659dc11141bf887e1012025c04b21cd06560b681651ed61fcc7e4404b832a189402540edab320f842c8962b071d012e1188195009607d406e83711b4e439472a803b08fa092442c919707760a04b0b9303037e43ac94b91a31699039e91f80e701d908b601d95c530d2249a0fac23100961b8a0dbc35326bd032613f83708097065411884a9032a18f402540158b221e2400a404b832a08c402580c9045a5a2c0db40c98462065402580c90bb239548ce827f21ca2d5c0ed8599047e084c5a68b5d056a2d82064c5c5048207d4b458226809754340259909024a0324204932d32d6482c5d990e48193543417080c901bb09fc72a40c996ea2ddc5b786070bc5012ea8680c908124cb4a2290e51caa2ecc13f920b32d6160c06e92d7009664722c1c0c100861bd2064d50d05c2439472a827f01922dd20dbcb5321c9054e0db835f02a50906120920b00ad06562c195a90cd104e693e97350b8a4c4422c8195234a4fcc09c4669868e08c433486e32f76029c37044858cae1212334c583068e19a434346e18b2a1b82334c08d2b5211642ca86690582632436ec1cf168d160e36e8e55069b09fc2c14087af2611f401d808717ae005c988923f069a654420e46dd8dba1c0c22a932d080a5eec052867132751c0e36e83470b2a19a457586ffaf76029236ec2310dba1b8eaaf90e48dbb0d1c36e86e31caa09fc25986ff1dbe42c48098f63005a1c9a37fc27f0966404c7b194c102ce204c405856d22ba52447e184fb0dfe1c062d3932c8dff23bca368633329e43a2371c6dd08aa101236ec3470b2a1b7405286e18cd22baa36ec595068e43843348e550fb609fc02d8a550dba125c37090ba8dbb1384809827f00b61b74b3646e18c6a4dcc3b746dd973e43a233fc4e102d615dcaa44599a3be0b8454d4495af52005a1f2c3e50b3111ce5eb8494846308c425c83470c4a56a46d3859508b219a4bde9013025e60a458842318972) (ReplayFast.packedGroup 6 0x13848b7863304ee0a04abe85ed004e185a04cc0990abb256c2ae423f89c215cc11f4607808a41da300c515201252042d2d7cf1f6511b602296291d810ade2d295111d9d0346a88909a80e303241a38087015e0344300846d07de011430380711d563b5cb09951111523bec31a98072f9e3a72038c269044e18bccc280f900e25f3c0e7811716862d0415b8b448c5f011423390112c2606a44548817248e01ec95890ce8c0f181c2158ef68c0f10ac233902b2c2606a44548817248e01ec958912c8c03034406480872cca10b46da45778856441a2aec9590e9a01ac55b81590cae1bea068c0c9068e0344057855d2c2a22a427083ef0aee17ce2168d308aef205c022846722de14543198277050217b40128027002e36646de923f08f660422aec04b161903460648347010e02bc02596650aee15741349511330a043406885e381ee089a068c3ef08ce58544558835118a22a406893b90be63a44be783a91d0503461f796151156208c2f18e852342128401180d08bc713842f1455d806a15cc1f7859514a61d345b886550cae2e8c37d8ba902b25064039859f0aba4b5a2f9c81709c21454a4f9273087e11ecc6497bd1e39178eb0a88a922de18cc2dad7cf04ee3e4c140957c8aef21142bb83088b0f59447444577ac2a22ac46293b9008a15dc61283fb1d1115deb0a88a9102e13841f7916f035218cc98d957e88db03ac2fe40c98096421487082c1019211b407580af068e021c27092a90b6a10bc16b8587203a406480d84230aee125a2dac06f088a09dc14084751ade06a403d97cf2fe2206441a97808b0f06a4be781cf154111b623682c08abb10fcc18446d8aba11b41a384e1015e03249548da705ae43a4325847b0bd615dc5d8827a8aef4a54325847b0bd60a94ab688b52ace510498a87350c5d1576064989085af0fbc16b938688db0d1c04380c90096386c418846d085e4392236c4e117ce0634be7807303be35742228281035a507caae827b1032351c1a9835d106a5bc40558146858302bc76f416f882a559c32c40c98096421487080c9015e021c1a3966502de4f4c1f782c105cb15dc0d497cf039e16545a342c189c20b9418897cf103e0f5ca4d40c9a1c20324858411b903201ea064c347015e021c02580c902363b7a0b7cea70aee5f3c16081cf1d32057cc2a8b1b03263a2a08dc46d09c20fbc02e802d02361b9c1728577035205bca1d84c51032206c46288a1119e4ee431985550d3e0d24be7966904ee073c7898fcb18a25924ace42e5a036319c3f192952f9e3c9c140955d1f250326b32808780960d1c04380c90aba0b9426a8467008a41e46c385730a9d1576064808700960d1c17283cf09ab011471943cf88ce09fc02290790ae65854b6c961b11560c247a1880d024a0becc6b83b180ce05947d242e581920d1c043833b0483119c0108045078254e2064c0c91ca9046e16b9298819343840648087068e046c858827f015e3b7c016940d2025046e02580c9068e09fc490808707de02bc02d880b102a046c12084e104fe24844089189063a0b94319827f04ee0a041788ede85cb09fc490880b1da63d54c7081731f6d090606480873121046e27096c725c6229a064c04b2109021e1728e6101920b9408d80af010e0d1cb0a88a909c2119c12082ff885621b2172c11b0192021c1a3846704fe10ac01089212a72204c405857310b6234440b80af05ca3ba48858cdd19c208d2172d511220d046e0648087068e012c08d8e392c2a22a4270857308ce0b946ed85151c8211ec325885d035a54cc70142e59c725854454857305ca1f6c72086350b2a2954529874c85cb300417280931c8225642ae411b8192021c1a3804b212609fc02d84670ae61384b0a96d92c3654e4455800700062034a5b863300ce059408d83cf05fe3d443f98fb285ff11ecab682ff06534ac4b2642ff9d0e30743f1411ba2f24a5c80440c9810e012c2308347019202bcca2811b05fe10b468e42ff879e585445488c112b20fbc3a686330ae6119c0ec8b0d05c22bac270847b0bd64cdc34b85870f2a1f943eb87dd0aaa2b3c57d94f315f1046e2338021085a0ad4a9c40c9810e012c1a3811b014625644ad80c91c72376c68a857309c258543a68027296e22a43198e41102e17b4140934d1619046e0258e37068e021c025909300b6119c2b984e12a72001c00c94b7252e364a043c0870096046ca889085015e395413f86d11241046e043804b068e4214057811b06b61b8208dc11b1cb6397c60585ad23420bfc0c482fb07c22b9c17542ff87de395c2708ddf08ea37cc9b4888f0a2a45bc72e86332a664a5414082fe823700d4870827f1242204c2b6880b0236049419498e10762130c7e343b184fe16b456f849930750ca66138ee3185261d43f18ee48237138413f89211022462440583ef023663848b78633063a54cc789431d82da50a4250865282373b8c2d68846810f021c02583470236395418e95f51026202c42d88d1102e369c76f868308ea662499f411b809602bc842408796f6012e043811b00960c1e02290c4810f021c18395a90909036e01a80db002d0c1e1949933060d04e625981388653012c04383070c4a11cc30043078096046c114d117086236ea043c229326608a4043811b17ba012c254867901db115420284ab080e1c3ccf6847b31ea)))) (q (q (ReplayFast.packedGroup 6 0x12fe0428031010d08fe1a380850062419411f8e2687af0114712423f9fee08fc1eb859107c21e243fe86cb04460054acd808722f21c140c884bf2302168225fc125043a0edc25f9249020e168225fd68b0e7a635c91d43d7ab36005438283e10f121b2c0c8859108aa6784b9181f52cee1eea154d3ad006a54442ac843f0552105a11fc23f07ae416c236c57308ce586c79c43d7824a0624043998527260d3601a82fb04aa039c20b9343083610fc9e68406847f08fc81f905b09c215ccce08f38847f021c81f8125085608fc1599068847f10ac1f7805b09c215cca5b804a844710fc22484ca82673fcc6bf81111e7103b622a840501da101c37f993a81b31c8c20d4087808a412a042c03120a101c659089208097219c8314031809600c484c80712b5200c40258e37068e012c018808701b204cc11180a9069a11f401d9223047e021408395c4847f0d1c0258031010e0364099823f00e10d3602284670612361c2bd854e847f09fc11f8222864717746604223869a385c68a824d1bb504ce0188071009604cc84e87890b220f843fe9297279e5682099c0d9010e00c4038804b068e028c09981d71b2a390c7da8ed12da64d120ebc1910b221e241f0821f2d961ff41db81d68267028c23381331b2a390c76893451016205ca469278826713ec0c881b30b220f8400a81f504461cd4bb181328133216c46888170469021e03895a901b20d1c233803100e2012c0228087108a0b0424388ab106a0264121832307ae380c70b949106a237ba1ebc0450486119c24388ab101a211413f8067322a0d4617d802f2cd2005cb1297668647011412188450c1d090ebc98c7e847f5ec493c807f156d0266052824304da0c8c6ed8e17013208fc720432384fe0c8a136c18504d9021e01880710096021c71b827f03222c941e88f4705f6592c84e408781b20d1c233803100e2012c3f98351090e22ac4068087074e390c60083e104650e9e13f94c0810f13ec0438f5286a315c4022835084e75fac1394351989a0644a99953506c6597483b844b0c9a536cb9199a30022243cb2d432388ce121c454881711562034a9c94c100023c8ca1d8e8685df3b1484d88eb0226190c3089096858315ec8004243839e0d44550423f847e49e2027d51120ed012610f821d233a01248af804f048508b605a92d70add036602590850063012c06c95cb01b217dc1a380710062036416095a917ba08b42338487115620348128cf31cce0264922911d0fc63dda160c045263e61e413482ef21be0acc9b08125040e085416042ef84d24c7c2c8830705664d840928207058307ec7338f772342201491f8b3516622c6a11fd5dd2cb903ae2bd809881b301c4ad4834700620364075823f0b7d09360139998847f119c0109539085a160a075c03101b20d6c16c833b32fa640a06cc031068e02bc038804b01b217cc0578ef31bc2566c24c83ef04fe10ac0108adf0b4e3bb4ca682692a2218ac1268ef081b300c4075994501b20b642168d2681b300c40759945008a01c42c881912b361e241f095990d4e1b2c111821f0ffa03641db842d2de23662075c03100e2012c0758e6b00860114215911b112a07fe321912081d7566c00a870509e2566c075920d238608fc25f40ebab3612643c4804504fe10ac56f85a7019200d462491c3097e07fc20b40c989d2430a018c03121cd021ea9a84ca80630b04043803101d601c41a380c9203a36ccb668819101a20d49a28e5f23563dbca48947f1f9903261a38087006202bc07580c900e2021c057965d06c65ec43c4818524f202e41c483a703a900c61a38071010e56a401842b384d26612018c0af056602bc1ad8185019200c4be3803505de130c97542ef89f646d48e080b9248500c63cf84fb04d20bbc5be83232e7a4ebc008803129150c8e5be884f03aa0c8c9c642ef84d213ec8da91c1002202e49d7980302610ace72a886b202503260e783d71541021e87580af1dbe01c4cbb834700e20324043804b328a39542c8827f0042019440588171b4e0bbc9fc828105650bbe013863505ae0a24b18854315d50aceacf934f21d103261cd8087a1d6021c038809d04fe09a4064423f8b4207fe27b843f09950326acd849926662b7a043d7c700e2021c04ed31f1ca9021e01095f5102615b4872827f006a61d417790e880e3012c03880872131023e9c394cb2c09021e038910900e2012cae580af00e23bbc0478347010e15cc0578071060e61e4a88997d014a409404e80c92c0a4472064c8a9293e10fcbde409d8ae65d4c46293b91f1a02660ff9604811f021c03895c3068e021c038804b060e00d42b9842b222e09a4cbe8057024a085425d809d1739021e8738071809601c484980710192012c0438347011e0264b0a88ab106a22a42ae80a7252e0acc01d8017015608fcbe79009302a3eca159c04508ce0c2484086352f9e3e940d18b0681330264046855c8133011404c830903f33b04a4088d6813358544558835234202ac04c8ea52f9e0d44afc8e948133585445484e10ae6119c300864b08f621740d485b4811f0d1c06480710096021c04c9615115213842b9846703f2023cb0a88a9102e15cc30b800d12b629544ed8219144a0acc2f68ec483f3205c0228d8708da009c28a807925624202047c08f24462bac0fc806a8c2f3b14b0a88a9102e) (q (ReplayFast.packedGroup 6 0x445a11dc11305ca0214a0a823b1cd64274022804308560ba444a81ff1de508ee042858f02260b941f0823b1c6e0cec23c8c0d085639942d0927105bf134c26685ef0bd20f3211dc3e1010a163c172941504760b7c177c479006a163c1f0962b282a3224938841705de17c4266877726cd0b7e11d847904fe2484409880b10b6234440b82e90b42544493884d3099a17bc2f483cd05be2f0c615823519e90f36b15880685d309fc215850909763dd42508b6a8477011483b81bd808a10ac7ab94290193169c0644113810a044c83281250b1e06241f0821d038606f4b158c712fd65942089c2e5010a06245da82e9031614ac022811321a2340401a87e08227447c0c48bb5024a150c01a847924e2661448784170476134c1e68e6b282a3bcc13f824503122ed48db812508d6044c2a7821d0ae254e42438001115620349c184b4879b0f641e683248a9f11ac0ce84d11fb1150e02290c88a5714ac02281250b1e06241f0821d038606f4b15818b176a150c85f452b824a163c0c483e1043a070c0de962b176a14ac2a183068a5704942c7818907c208740e181bd033a58ac5da91b7282a14ac2a1c03508f2661492484170ac6542a295c0451c8e011413f852a89e301142358fb909a30594b11800510c90e16927908285d30b941748045024a134486442e985ca0214174854307c20624278858f2c56049410e81c3176a06f423c92490709150e02284f1217d0ba604282e505d21424092858f03120f8410e81c32c562ed42a7830685d3142404281250b1e06241f0821d038658ac5da82e5282a150c19d803508f20ba440087ff120e1e0c2b19861083a0ddcb3a82748a87142404281250b1e06241f0821d038658ac5da85430a9f00d423c82e90ffe158c20b454384fe0b9409280850b1e06241f0821d033a01148db94150a573ee40b29623000a002c76a852788d650da268c2b302310e162bb909285cb599417242e988f2049410e81bd24925a2c077870530c10b96875808505ca1e1c2c783e10ffa1eac3d18801339a1e1caf8968b070a0ba433684d1044d0b961729050897f163cb7381b9020661ca172ce5521d6439c04294151dbe0b9487484ad91d64cd408944858c3e5432236c80b102e204c468885b2176328c653823485cb0b9404283e126ce1e2487042e5810a1e9c2c782e52a220f8448393672a161e0c8ce9984868f439484285ad05990b96873858f0c260b9403b90b085cb505476f407784fe4dac03b83d102ca313c3f18f1280ef1e9c2c7847100ee019c0ce880b0a4e247a167c635323507d684890bd1cbe0bc47734085802a4f9c0424183808a431a0b9c0452185031622b8405080e174c11884bc810b02149ee8014810b07d40428e37010a640c72a8085818a31ac042414b805e024cbc99842810b005404280c5029605cc167818321290b3e02291792105060e022845b01265d7c2c887852e4641dc7d48f47244613b40ce93ea82e7005404480c5010a116c0c14085818a052c00a80892ebe05ccb079179010905ce8bc97a2818b0054b70801502e603140f5c45b03d64272112c46b31b1031600a81910ca22f74062865117ba16443c2918d299a561cce6844926226524be34173829605cc112905d207e416c2708573010e670479c8125056508960b981d7029505ce0a5801502e65b841554173829600541128173047f119c7a395ff212505ce0448ec52126426c144957d02e63ea2112c0152dc2052c00a863f281e008423385770ae6587cb3f974e8297052c0fad6e10029060e04997c71982571423e95052446546c16792da829742140a591792f8d052e00a90eb20a25b84a028edf21c6022487490e1281e4394842828902963f0caae8f6282973d8c322814b02da50a4a178b1e82ff0894115413986661c5a042c04520f641e4aff8f4280ef33ec0334015802a00c4830401580ee0d1c018801503ea08fc0429051010e671c7f98ff7027205fcb0988ab106a236c79c99571f3505fe00a947f010904e623e9793338e04e2042c077002a08fc0fa8031010a25142ca8087338e66ac0978133162101de00a823f03ea00c41a380771d6e41447f981a902fe1164202947b030614ac36e40778062416c0fa8015047e323c17281f5068e00c400a823f090a011475983092f9e3e6403b95db001617d2172c1f5002a00c41a38ff120a60b9475a43c7af9e1b7211fc031207e0d1c018801503ea414411f80af1d6e30141f7817f00ba5f3c0eb95111f36418c27694b683eb0054312803103ea150c828423f810e41420fad665002903b6470903e802b00c47138015010a00c407680a90a8617f48de812f02662a0a076c3470062021400a81f501da5eec04340ed9fee029404380ed0bf907d60bf84671fee01140fa80af04863fb424388ab101a49141a88f3283eb0294043997d03af214481f417f8af63fca001c16b0af6119cb6c974f0df6195c00140158062389c25f823f00623fdc832846d02fe02bc81f878907c216443fe80152b36064422a83c7099659dc27c86f32d8105fe00a959b0e0a1e241f085910ffa1b2c0c880a303ae07d4353821f2d9624244bd817f0e6a12b4a7293c5288256248e9446d897e08fc04283470062150c82d8ff70a9e11b401d97930fc1153e7fb846d1afe006475b8c75004e0b447cd80b522fa5bc22a1cc05207d) (ReplayFast.packedGroup 6 0x372069c083010a034c095c76520b5034e06e8093010602143de808b0562035402287bd117e034a06ed0510107022c04287bd01ba0ac40418765008a42fc06ac035095246849e9979908f2243c20b87e124cd020e04287bd011603540418035255604dc57d4083810a035406e812b0105040e3d78e46810702143de808b05620b1c3278103005e505492a85930106035c1f5879306fa176411741038f7a0aaa06ac0850f7a022c06e8093008a040c06a4137806a04dc2028409087e176400b84170f2648fc9338755340104de38581370f25040e15882090205035606e8045012602143de808b0256034e1048ba901a6164c10782192f320e3417d80d482074f4c01a83ff0086468425484790206243c20b8b13330a134c26684852fd62ef40a68bb90bb24db496c84ff06d50aae1048afa829b183444e833081bb021415580dd010a022c3de8afb0c9e08243c98b690d9e053206ec08501161ef4049820901ba0212158c2690ba20d8431840dd81ba0aae3b290e081bb03745bc42098c9e0824367879284134aa43278793029b1b543698cba825715fc1f3411388d6119c6f1408bacca022c81f808b1c4e044c04287bd10a209a4b28808705664d840958207042a07ec1098f3930b6630c1e889488117022c84c808b02260214c3c8269029a0c1c1599361042a084c1a2414d84d22fec0228bdd0f7a15c42bf8579221233cc8629111056654449b084790256081c0fd92710b424a842f485ef099a523c17e820934090326ace9294811703240458e36827b0a241bc408b8192044c0428045011604f430395110c86426a045c113008a0324042808b027b0ba409e408b84fe044c06480850f7a11ac0a68035055611e448791a12f32082c1638ab70562121c5b8964d041e16341408289164a022c13a835d05d50ac65bb85710fa21f2c1cb8b6105622de2105c03508f2243cb34929527a6082cace42ab822611ac13f80c9010a0aac17999e9090e0004454964d102e0a0414493e9252a5ec47d9414d808a556c83e413d8f7a31fc7608093282a053483d80832e7e4202064c113010a2fec064833b05be3784a889041006a0fbc3de805d22c60acc10a81fb1cd20cb4144863508f20bbc93885dd021e227c47d84df103e15ac0a9949b291e0ed409e8e08865b1ef47348e6305121e5c2bc999285bf044cc8180c997f6044c04287bd04fe008416699e9065a032401a95110c8e11e4134997d0566081c10a81fb04260b7c03892a10b4e523c919863127ea0e1a064c045085609fc85f90c1032216340648070865b0214089827f004267a402282cd085615dc88783a50322163423c80710b4e00d44878ce7040a4684ba88a9485d345e476242e584322e62166c02118a5085e0b6876526e2085c408843b2825044e828966521ce044c8428bfb1dbd08160c884fb30b60d8c1a1953304661934102820882273954042827f059a1d843b282e9065a421c6408c851e8a5304409880b10b6234440b8235211e205c0c880750f7a192c0898fa707a21034172858d20ea564c56c95112d91044ebcc811308ea4222196c76521c2064413f832d068f3d8c1e88b24865b09fc49080751016205c40988d110b60e0434142e985d24212172c81700ea11c417242e984fe0624490880b102e204c468885b176a01d466587e30d05044e089927885cb528c2089576859b421416685a709d20d1a089c19d06c6044c03d413d827a2e0a089c28104f9034e59d820f17510216b3280d327ba044c0698089010a11e4a0a9271238e182cb3a423ba13610ac88c411381a65b8417280450749034e069811305ca0214832808708f207fc09d967308f200d420b84d3121e31c411d91a083ff021c01a8479121e31c481f842b20be46842d082b324e2499c2f7850111e1034e08982e5010a07fc0698bdd060e447c23c8035082e134c09d890f2ce6005c11dd7eb020652d2069c2e503fe044c04280d3067608ec73540d385ca07fc0898085282a034c779808505ca044c0ff80d304760114a0a8ed481a7034c2a18479006a105cbcc869481a7034c11dc03508f212fc0f740d3808a034c11d83a71026202c42d88d1102e01146578cab217e08d41ec423b9eb2115411d8f5f0e0223aa11dc47f06f5034e13f80451eae54c4409880b10b6234440b8caf195604ec11a84bf218e336427840cd89ce02b49d4935b0a3a033406999a1065a21ec417951683ff0b94042823b03fe2f7484c911f060e163c01a8479121e442427a842b2ce6445c2d0841909a613341b841ff85ca0214a0a82e9008a0e147358ef3023254440ff42e9810a0b9411d82e91c6e398427a833b08f259cc177c33b006a11e44878c0d085639942d0841909a617bc987915f33090ba61728045010a08ec17482ef20ed0dc62f785e90a550ba613f941508562484409856d05be13d425a84792ce60ba423c80350b1e50546158eed0b42544420c84d31de217bc1b842e989ea11e4b398035121e09fc490880b102e204c468885b0856163c20b841909a6133417495110c8617bc2f48cf50a570f5429687812c7d0ba66748ce5046a0ba488c44b584fe24844058817008a0e946d4864307b3431c1e6c47f05d31e9c446864b107a1a7216fc57707ce54447748643221508ee172808504762f7488f90990b1e0f84183803508f210ac20b841905be))) (q (ReplayFast.packedGroup 6 0x89c66d85a705f6566c1028f6b093207d61e88896829b07a4045814b2dc224840a6830321d107a6045814b263e020c0f4864b2dc209a4634827f04ee089c66d82a505420bd417e41e98106022c0a586a90c9609a498f929504f60a0434782272a4607d41b7837716c5052e0418c69026e052c0dec6b908b619148e383390c160ab42ea85c306424c44265414b98d206f40a58ed308423b8a0dec64b0112164413f827719b60a9415081912cd20f848af85470439052e63489211026202c42d8817252a0a0415282a122ca0ae4654824522be0eba078c5910322088cacd83e10f121684938848b2b420e3430d85e90e26474c3fd40e78f220644b8d86230b8e18540d2977f24e2470c59140cf84fe2b7a045d6650115024e02290788117039c0458093019e01148bc9078819f022c8bc809301165054073975f1c6e011483d8f4308ce57fa049c08b22f2039c1f3808b282a024c0418c69019e052c07840cf81ce4834045917901ce020c022808b015e0224a0a88b3019e5d7c3568f57008a1284b0d8bd10afe435a067c08b01ce5d7ca0a842b008a0dcc869408b8116033c849413588d6585427085151151033e0458e3701163b14067808b01ce020c09a81bd0c0e07a401a8479121e31a432291c7029e08ac333820083d308fc84a41bd826a5b840f48082826b039c067808b0106426435c8135066e09fc03288131016216c4688817190e322c11a909a826b0494159827f008a420463c8c7d079e41ec04c91b70761033e0458ec50106022c044909908c2039c022846b019e544435483cf20f6420c285857f0eca5bcc3888fa4819f020c04580e7026e033c3038035047e42548d0936b1245033e04180e7008a0e9401a847b121e31a43f1408b8116398409a96e1019d04d609a808b1dd200846708cdd221203348854135819e039c022808b2a2242fa067c08b0aee039a045c0e70116033cb709902819f022c0738083019e410435d833b1cce3784734863507de017414482e11cc611e417792712ce61774c7f40cf8116039c17f833a8117022cb70808b01ce00841f780cf026a54447778ef104fe01942348813101654e42b68160826b033c09580e6819f022c0418021019e076413481bd2a220acccbe86bb021a081c0fd821309761ef4104816d2852128409a8b1716562c7419586fd227a4774a7c42099eee310461f80cd1ef106f607380cf0379080e61b8c351ebe3d74066c27f01320192045c0e7019e0334044842b01163dd2066c0e72b22020c35c813701ce033c066842b08d6008488b95390ae6082c14640cd88d60084022804321b209fc2158065048254e47ad880b101e2044869816d09424574412918926d603347df4195a2c2526a074c125006a069430e92712efe11e4b82923f0d8e03a2067c083032a033c0f4d40f026d06560c481250106065435c82fb04d264c4c304195810606240928c6905f603bcb7f87e281cf5994842808301ce1ef409b81952dc202ba0cace550106039c3de81372dc206520d2c1253309065604180e70f7a04dc35d9511032a43c477090b304fe4ac41784195a1ce039c13f80210eca49ac0328811231210ec18e85a9298904de35f80890d79039e07390848133204c04c880a81cf020c0738137034a02ba09bce5501ce09a409b827f2ca21ea4b7090f1032a08ac2d38896829b11b485c41378106039c09b814d034b1ab4875414d9242202c40b881311a2216c34190e6826f1aa487540e781ce024ca0a80f1815e0224be395052b8a3304911829f27f5039e72a808301ce1ae407897c7238e4684b0f860b24ce59d4bbf40f181ce020c35e940f0d71039e04490e704fe039c3d48adf0b5a4392073d7c70106022435f812508f600d49a1927100ae0914490881310b60afc1dd818905f6618407380ef0f061c142c780f0810b09fc8734083810a4f740414085810a020c0f4941501121ef48e3953f2dc2053ca478227058e0a5c1bb91ba8257011476a408ba38e50a40a793328107021404580830f7a0ac406a40d38afe15e4892408381a6020c18340d3a1ce020e045863d011602143de808308aa64cc93e99e501a631c409599ed080e10142e284ab026e06441078539041a06948e995a0826f11542028407006a4eb49b0993b04aa4d0c39291bf2fc2457a095c12b01a6021a095d05101a7053404280d30ec2022c04187bd3266679422a8191247204ac09b89410f9a193c8d8414d810a034c3b0808b01061ef4c9999e508aa080a069c0d301160534801809304110536045808308aa053410c99ed080e1014ae4993a84330534069820985b20cea0a6c0d3010a022c04182090299083e3be965b057a1c8cbbf4209b26603520a6c191008a1ef4c9999e508aa05343be82092dee12ac93e8cad19624db496c822b25c250ba104c0450726113c24388ab1c8e48d413f87010cc105360c887bd177a48e410480dd07760534caa40d39caa034c16c42098f7a15c43e887c50a722e64a808bc08407064491c812b026e08640d2814da3b6568209bc7bd0a722ebca80841282571d843de85710f961f3c3e08539172e54045df40d38116020c0c88cc71caa332c069827f040649e43278c83068d03761728ba881a706446638e55199609fc8dc8205068d020e0428083025602143de808b01a62bec06e8035255604da06ec083010e) (q (ReplayFast.packedGroup 6 0x4d7c28d91cf0ece06da09dc10902765f3c0de8469034a009c0df94c900f24ecc7d841bf88d2597a0d2cecd034a10c42d18eca837b06f40c997f100e611140df85812c0a22a431a84691d2a0ea40af935f13360d4c1658278837b22040de81bfacce3ea20dec4690c6a1604b0288af11a24c3445588c51152306c74a8e8709ce0ea4583935f2f7e146c1fa83f30342473c25181b78ec6514a0d2d24d1d9905f62709986829b0be4375414b82c62a6209dd317213504260848ff7008a5f64b2896e9027610c45ec982f1b0d04ee83e8c99305d04969af880a821338dc7fb814b262e0424092813b1e8d04967a881251d9d04267fb814b0b02011498b93bd3152042409d801b1e9d04267a89081328e04220a5ce371b1605340a584690a1200640d28aa91e4602840be859d3136402a0d2d6e907ba069413181b718663a1c0de98d326a63c3c0ac985b06c65ec41c1828f047106f6405880d102e22ac6599159050262847a941b7834a54c440688ab22b2202c40b82631d8a32cc14098a121390696c9c817d88d205b4a98880b102e10c47658cb3050209dcbd882750c6606dc7d7414d829611a4022850931520a4c39f827704ea18cc1a9814d26be202cc698ca51a8505367d288f71f25052e02293172012364c7a8908102da54c447b880b1d9e205c2358cb3050209dcbd882750c6606dc7d9413b88d2647a092d60b2a610426a98881110920a748b38d5881b70becbb0817d01b61b5ccdb93ed06be1e341c540f188be19142fd86730f0e04da073d2a907f5008e056802309ce057c4269369106607848e240db85f623b206ac1370b2e114a062c4bb02f6663a045c7bd01071aa400a4013aa7e0db400999fb2fd608aa024c02b0972012203bc0452c363cd2024c083026e052c06d804900ee00ac31e833b018a020c015863d00ee012406d80d5026e0cec634808b0d71035601584a901a9036e0c48125010604dc1f08c6901b6163c10e80d5006a11e4cc2890f3351036e0c48125005603541a6998481ab01dc015863d0676012604180f10056035404181370092036c01580d52822020c09b807701120114634864b04ee0a0434780e70b1e32c408440e7808a43141f3827f1daa593441340db810e01de06d802b0c7a01dc06a8e4481b7020c01580e7027600ac041813700ee4124634847b24e21a2406d8077209212a4015413b810600ac0738083026e012403b813b0105036e06d808a82770224634864b04ee0e0413d86910d160d4c9388ca9217242cc7db87e304fe139c0348f5480ef00ac31e80771ca9048e22a839e8213192c13b96690542151c06481090ad101de828808300ee03c635c93dd005501de0418137005601dc22a86f2810b11543a74077a822020c09b80f1010a0e0403b808921f23d9c8768fc504fe5dd4034835304c902160448381010a048a078c083026e31a4078813b00ef022487090e71dbe332c03b413b99ae1f8a078c083026e03c43f58c488247438476f84011f8503c629f80f10312020c09b812507c208741d5958281e300ac0c48083024a31a44bd80b525fa4cf4a0d917d095e004c66588030a8a58d2076c03524e25dfc36381be81b700d4092805708f6243c9a182c90b1e66a42698aa707aa101406d821c81d311e426340e7a7ba1ae2067c61d0c4649c421f8406811700d49a1847b09a604ecb39820080a312ccbf2404fafd60142015c0cf2cca03c4074808b0106039c01580ed009d03a60158e270056022c078804f01061ab445f80890042418c04384692e9e0564074995320b6093c79c40f18246013c045802b01e2021a091c02b1c4e013c1f7808b0056020c04395110d76418c830863504d2069482d81ff094a4172078c0832a2207a2045c08b019f00ac81f408b8056022c2159050813b11a475f408b8056417a027d051005700ac63582088057022c98f809d019e01140a68269010600ac719997d0566048c10a80f08057020c045814d2dc20274067804504d2013c35d859100563b04cbe82b3024603c6103849d03e900aeb70909904fe0114134822b01e2169c63c802b2101013e067809d008a013c0a6c08b010606f4041808b009204da067d085013b033c045808318d20274104819104165444cbe82b30246085410981f50e46186c30a85ef029a457a105d31f067508260458083026e052e0a580490d71052e044814a813b022c067809c809331a494a96690d1e0122067c08b019e02bc04480832dc2052c09b420388ce08920a6c2030d76116c0a642038f12088cacd87fb0b421eac8df41f5806a49c4bbf86c711f1052e22d87850b2231a4ba19611099656849e784f909ee5d5c3fd871f2c39033e0a580450116020c10481bd04d25b8435d81f50456566c07885a70932033c76d41f5adc209a402280210322594411587892b360f8407883890406169c24c836303e90826325808902960114045808318d24a54b34827b0d1e012409b951104d2089ca91830731020dbc13f8b630709012615082a5032216443c483e10ff60e3438f87070a8e0122100c03508f6243c139414d8f22659a0a5c14b0116020c0a681bd2dc207a607886ba837b31a40de8136829b052c01a808b010631a4044951108f604dc4878591252a566c1f087890fc646cc1bf925682973b7c041808b02965b840f486bb04d231a40a6827f0456) (ReplayFast.packedGroup 6 0x1e8c55341b5ab8a06d40bb9799247e594a0d8c8a5090d04ceb0a905c81e702a428489450472165409781331501035635c80150f7a035206ec1d9175203745a48215072a2c4c0798333036222241e14265a47e56c426b4255a6a6389a127c281033a1c3208ac46b0ae6585411f88a880ff011c03f8115191d06ae2c08ff2822b011c312807f9fee045403f808908f6389c00c81ab1d7a3064751816b037a41942188ebb0bd62bd435486970f4e00520d5c46b003206aa03fc1151c4e006403f81ab8e663fca08ac115035609947138eb7003211ac013824f0862417c2f58f9b02ca149c2ce819d270a4192127c46b003202247ce824f02ca167412a426588ce15cc139801904ca0a6c749426584e600642b98467004e0b44218961b04ca3e7a139cdd91c021edcadb41ab822a028c9ee8eb71c4e01fc8309063004e00640ec850904f215c42bf88bf1f3631bc63983e131a60594405880f0a4e205cbff8809033a06ac139807884f3006441f974e84e7251c1109581255909963618f0c84ab020c832424f886241ba11fc817118201e42a882813001045646495350629027600a88ad15d501fe235809c808f011c03f8109808a366203fc047021201fcafe93170212011c03f88f7047e04541078dbd041614241808241049e139c0368dba822b3fdc08a807e849f3e4c00d8d66822b5e4c08a42419a46006c688423f8212011cc54807e844b1424c58816d1a7d01fe03f93171b79084e6a895ff1b9507460448dbc80ff01fc9c796b31ae204fe69894811abd01fe7fb8d1b00fe04fc109820f041614246aa846903a25d3c2438001000e22a440b82251a565ffc69c42258bda0a0423c811504ee11443784213841611a4243961b1152205cc6782251a7e1cccbd880012731082e2c08d70827f01fc23485092f32083c09f8d491b76357c698967f2a6218d4273880b102e00249af820b00f107462348107090e586c00388a91a7a5ffc6a8413f97de045203fc07f03a204fa03fc213117211a4b84961f00fe35d4c8f8d4c80ff11a4b0d807f000634fa09fd78f027e15cc6a68d351ac654c4107880b1b96205c8ae800926b6082c2f6413faf1e11a4112820f2c3604fc6a6422588d2586c6944213a9ce07d410984691b6e1384112820f2c3604fc694422582ee0f741b197b107060a44147815586c605dca99985b05ea112c22899512e8e0554111c0110839084eb8481d083eb15cc6db41d183a22f1c08a41d1af1e083c09f8bf5022904fe02d84690ae6585408388a9000e6384aa98d66820f121c455880d28ba357a06fc19f053901fe6bc991f1aa101b602d8469296e001cba74047821207d402395fd021207d403f806d0402011c47b80df00363ca470c95311016629c8ae830481bf01fc036804704023fdc08385810402011c036807f11ee04bc284813f0602066cc53819d044a5094ae280df0ab62c1209fc201008e1b7c036410791ee19dc2849025284a041c0ce8224820f11f401d979307a64c0c14c822280ff01b4100804711ee11a4945807f0c6a006c7c98e19003205942db880b0ed6629a03fc201008e01b47fb88f708fa5e4c234807f204a04fc733407f88ae0ef4ae684af0b8101b6100804711ee11a428488bd020e074403698a72c0a01fc45588a9101a23041c7824080db006c911819d00da40820e8c01b0a1222f4b0288ab101a10e47c998d31c31041e100804711ee08fc08398a7033a399c7bb81d12049041e47b850908ae5094bb983010336041c1e982128483398ca6a95311e5908fec53803b2dd2153211cc47d007656fc2a6922280db585445788a911a2230403684c503fd08962188f751cca408c0e8c581022247aa083c47d007619dc45e8595151e01fc594810703a20c641db8b370cf608945994107863e041c20e82258bf2652c2e7422388ae66b49ff822332a2166c20e84cd15da0f12111c457077a159c9ff856b099a502c3da8aed0efe19b2109c509117a165459a4047808e084c9c796b31d5211a4b2188ab118a160474d933b2f7d0876583821983420692109c0472522011cb5999ab271e64bc2188674841f19142eb91c72c4e0b1411541e183c2202a106c409080a515c37c8aa6808f011c1068de108d2009c70c96672c8622a440b87df00f10836a73846900321cccc974115add21f84b28801111e5011e02394e7324606dc218863508d204540b298d31016205c9af933f04170d4c6214115822a1d7c8874115804e006423482d12c2a22a440b8431267e0a04bd88fd2808f011c0db843108d2445c22b81151152078640b9726822b4564301911a808f5094733942507ba0764234805b00323bbc013820d0416084c107857119da33c488f8fd50d66139c0b298d3286e202c407819d0356205c8ae8809267e0a0414581e1314206241228f77008e4d6c08a8353079209e45129768841f00641074213803211a42bf820fb1da5d3a106c0270032585416888a9102e4cfc14097b11fa9082ea12979922210806a73820084130b4c74b4207a7ba0c1a100c0450862430a0ffc4670ae65c4a0fac109262e539c0f4c431223107860ec821d021a011cac08b2c837f0d9c05e936d0a02054cac596e6837b15fc3b2830a836f10c4776413b81123bba084cd8b02125cdc08495fd027640020d2c63509ce11a4b0294b7115622a41fa83f3118a))))) (q (q (q (ReplayFast.packedGroup 6 0x6f614e827904a2011c0de9725262e0a7a155d18f07350a7e14f80a11a3605561cd8d7131365f640aa81671a910a7e6dd8297852e624a0dec479053a09e4128804707fe3fdc14f85bf0736572cc7a8d711b6a00840b5858129a606f44068dbf11561a64b029892838b0714911429f88f202242df839b31ea35c46da80210d5e16040b594d302aa0b0c407878730be352444997950b4e171c201849928ae481ca058740826704cc3c386b105ba617a100c46b053d07d60fa8200853b09e4b9b829c841b0ffc1f795cb3126147c6988db50c6a083214fc4671a690a7613c8251008e0a742df8b2f1b750a7613c804729a20e6a14dcd0f1a22349468f8d2300be13b42bd94b68533346c6db990d1abd0a5e00d8d70842b4c5c10a429387fe0fbcc498d5f1ae2572c1d48db482ab00840aa989280fb0ffc1cd8dbf0d5e01f2146d88d333a3522145d52d1022462444b973b0a3909e61288d7e84e71e9c354869684cb471c11782f70a41095622d81d484a7117c1de85fb072214c2128c42d008d083602e874c80ff49f423d84550419011e03f80471afd020604091ac808f01fc023903e829b193c0a69658849f19148e3919b0671093606e8014849711543f44241af2600ec241845509b2665ca9d8693150d010601d864b054e495437792fb0152010409b8250846711f422a8407080a17342558232846f0a040c44233b1ea60b4212421d88b2666c039420d8c96143c32784f726224db49b741b188aa4e6c392840525c216f2023c07f008e64cc46441018b7a5bb2023c07f008e416a03fc10100fe362a080c07f02020422096c4ed1abd025e04b824a82030404023807f2b5236d2080d3171fee011c03f8db5020204b469841559ae207dc6df410180ea3fdc03f80471b6a08340aa80a11a3601d40d88db7043a04046af41b197de06c2111c5831b6d05567fb820d1a3664cc0d582232c7a05e410283dd2f620d8c1908154844736dc6af821d89da06b49f58d48842b34341208d24841b03042cc4201856a370203fc07f008e0804ad4909284034a44ad48b0e83ff11ac659824f268d01fe98b807e83871154957407f808e3fdc03f81c3161a181c84d909303fe0114121847d0d5e1b120ffc1ff2132006c80041ff91ee181a0eac7850d625c5a0e1c07f0386426cc9a80a11c6e006480097d931363d1c0ea909c8387070c03f8b0c83d75ebc11541c39fee011c03f909b2126070c35781ff00fa07aa0ffc0452e4a41da0e1cec5212638dc02297d921323d1c83b8c8d04c6193cb7481c3040a4254cd28fa88387009c234801909ea163423c979907a24d4ca1b880d033a14dc950828131421ed203fc20100fe011c0e141fb88d2618a0eac16703ed070e0e18ff7025b0754129927d09ea1154bc9847d00760a4c283822725b609d41ba83770259070e0e193bd2211070e885801b0385075601d8293314e23dc24a8274838723dc80f418990262344191810e80ff011c7fb807f07ce011422a932d080a12ac65883f880ff011c0c4807e83770f7414881c306ba1eac1dc41b1a4fa64cc27a845508f24b6c0dd81d483133fdc0c481b1014249f4c9984f508aa11e496d81bb03aa243c37880112cb9075627a845508f2141c2a584cd044611920ddd1412a36089c16a836f04e906c627a84790b1a49fc22a850703225bda0d5c47931ea115423c8507080901fe023807f07ce0cec09580450362430203fc04700fe06240d5843132663bb20dac45509664d44afb853a835706ac0c481b1086264cc88741b18362009cccc91bd1e5266947c98101af6249e4b2e8291020106c6c9983dd086246f46758f75334a08cc7e941ab9bc2062473181b1035639a41ee8c0f1cd615e42c482331c1106c601399991c3106aec918e690b220fa4359962b0f02009c7fb8635036205640d58d6d001e53aa0d8d82d08aa14e429a877530cd06ae0bc8e0882ab05541c14189a9ce2c3a06cc72501b104ce9e796bd0f0e0e22096c53b1646243c988407f825a083c733807f221104b6b0f812d026649e4b2e97b10766040608081d482673be4892824d205904b61ee910919e608ca03fd1bd1faa3bbc7bb99a52221011e023807f1afd03ce0af821c80ff011c03f808681bb08dc0fe407f80fe011c81f407f808e037403f40efab464db425b83f726e9037607780f306260372079c0ef30e20372077c62701ba00ec92d80dd01de5714153847d0076541498193d1037607ec13240ef854e11f444380ef04aa47dc09940ef8a1204b46f640dd9192142423988c901ba509405480f3244606acae281c50ab625447f98f9b20c60ea483040dd919257142628cc10bba00ec28483e5036a509406e906301de61741408e272cfe41849a99541021d03be831850901de0a0409988af04f22344096810f1e7d03be981819d026622ac454880d118209540ff8add1c5503764649425036a14241f28cc10bde17a42ee95c508fa00ecbc980751fee0624bdb853f30ba0704a6784d3099a0a04139820d117e06c445588af04f22314468828b088a0a3414b80dd0a2e0b9c24c8aa7042a62040774297a0ca1d9454681651f410a3621a843b09ce1a047d1428b880e131c997428387c21ddc1c4420d8b1e0f54106828326ea157c55384ea84f322ac457880d11a24d4c717810f1c5909ce2f486bb0c2a163c106840726ea) (q (ReplayFast.packedGroup 6 0x121cba788a902ca205c65982812f6204047f540d3855e034c2b9803122661aa489a410581e2009c8bd881711524424b0a911081e303c423c98f517ba447432585e7273609ec2668365197503c65ee81ab0032009c8bd8819101a4424a69945d204a5e647ea407da7ba38dc3d2808921360064013917b10322034849961f28ba3ea2038c07d17ba01c47778cc12b8a136c66085e90bde5714bc98bdd099a134c0a64071a84a000c76280031c6e5e4c23e825b00760414001801901e2000c03841058c8a11e408285c908ae4ffcc7a973301d219cc27e88e2820b000c76284790c8a5e4c01d84892d86105c269810481e322ac40680632c3e172c132873e80fb09ac09d4071a136581400190930ae6147a001d47100fa041c02282af08d610b4078813f00e2045404580031b3a5e6c24388a9102e192cbe782771082356a001c13f08f60454001807108ba143c27b85eb08f64e6cab384d6822b000c038845d0d5604fa038c0710229050e35483cc80e304fc03885eb312101c6038813f020e050c03e842d0c9604242df8d711b7e008413f872880e301c408ac13f020e0abc1ff80f1011601f4235842d022a121c3a4851e80e304fc001858d2fc20644c48813f08fe000c27a927f0bd6084409f81070286000c1ff85bf28a20b2413f832500e2169cc024115820e050c21681d0820f09e498b813e800710b46da81e5000610ac03e83ff0a3e6244ce884e108f617ac9cd88b50c96131401281148007000c21681071b9a051cbe78d68828f58544548817115620d403e805d07de1d3431984e1035a55f49f482810016487c0a3420da85e59420f2c42b07fe674409f9891116a00942f5807d08d610b432581091b7e5bcc4548817263617b2084c47f04e5000e001807d03ca050c235842d02123474010820b2a71042603e846b085a16fcb878d70800710b4001810883cb079414e814300fa11ac21685bf03ea0084a9c41e5885a36d409f814307fe03c4230842d021210ac23f829d085a0ffc2df99d1059a17ac9cd8dbf0a1e15849c241d1915620347e88d1a827f10b40838dbc80fb03c4216813f04f24c5c03e8279085a041c30c407d80fa62420cac011247e4d0a099c5810af63bd2083c107032a117409982af01e219ac0839977032b04cc0ca80f1055e02bc2168677041906560ca95a9020d065608397cf032a04cc144805d028618d4216846907de62446da8d5f08f2139c2d998571032177427785ec832b03c409982af015e17ca099c1072b52041cbe7829d085a19dc0788292820f16fc0788107055e02bc216813308d200840a1827f0c6a57d4a9c88131016216c4688817261a34c4144809929360aec0f18bce82c3571c0cf8194820f0114216813301e209e403e8da11a2e0c2400d842b0142367cc4d97d9020d04ce14e8133085a346c28481d908d200840b081d104fe18d4afa953924d6204c40588d1102e4974279949a83a303c46dd416181e204fe15783fc826710b468d813f01e20a74157842d015e11a41f7802102c234c4144813301e23714bcc821282c304fc078829d055e10b40578677236e083209fc29d01e211a415780af085a04fc2df828908d20fbc0108143026757d4a9c8813101615b442d88d1102e05840998bf10469050e07895c2827f343469c8d33059e34aa083cd451b4a059c17140f181e210b408440f183a203c4ad4810681e310b46da8107027e03c4a52845f085a5f3c8e382813116585445588c51122050c25093690faa169c3b09758828734a4abe8d3c81e3094c09f842d020e318c45c9605115223044558891106a2314a5282af08d219445ee83ef01e25f3c2d393691a7e2f246a68bcd1a7a5efc02f815f300e050cc0e849f0936079437d863b073a176a09fc42d1b6a097c0838253055e0a3405395fb030210b409f8250851b19445ee810704a60abcbc9845f08f20ef404480f10a625b0c27e9207279a330212fccb7020d094e1298107294a09e414e846908be10b41ff8595097607d41cd851f1b6a35c46a486af09c212840b48a31118d094e1cd8479020e09e4216865117ba1abc5f782528417082c6da4251885a35c2083c089085a36f41288107085a35c4b92961f053109462168d1b08d2041c010842d1ae21ccc6da4107820e074621681d0820f041cb8d85cb0735085623e8cc12e36096cb6193cc820f16fc10a802108d210b4bcc8db504a215fc0834251885a0e6c6df87870d5a57c210ac42d004211a40fa8db5020e5c2414641bd8c8a096c19c40f18c8a11f4bc9845f01e214c433997332b8a1d4c24888e2830b54fc8e3822b045e5b0c1d6833e82ab130432787e682671c6438d868480fb0a7413c8251008e0fbc7fb81bd000601f409982151a1a10ac690918f1a22347c0d4857b05363494b0288a9102e5fdcabf4133826602841558154826701f41ff95cb052e09ac1cd407d84be02846b8808900fa0a641ef81850265097ebc98d712b8a116c1cd807d053216ec24587ee800709440018d1a842b01d410a4003808e094413c829d037a097c00182ab0419000e023825104f20a740de825f053e36d402381bd04a20ffcae580031b6d0a7e02d83ef1ae635e46ba88b909c210aca5b8cc11aee17ac6bd425f853e16fc1ff80211ae20e6c28f8db51a621abc12f429f8b2a0e6c03e8cc10d5e0f7c3c3937f30bd) (ReplayFast.packedGroup 6 0xc02393451016205c01e81d1036d03ce0388003008e4d144058817007a06dc9c3911880df3304ae2806f0006011c15780f3054e665c26d40f381e601c40018047268a01bc01e82af2f7607a411b999681e700f4037992281e300f40378e64811f0dec09b406f811e18940018047055e323c94b803d0006011403780f1086241f2078c1010006011c157821d00de03c431280f2820301bc01e88312b52040208ac03d02e5040603780f10c4e03ce2188045092e11a422c803d00e232f465c90cd0c92590c458947b2f7a632442581591eb63efc8b3805f043103c6037803d008a10c486d40e5998207bc8cd817080df01bc047c03d161901be312813f007a2c3422c847d00765ef4c6481ee807f4e6c37481b0807b00f403780451c8e00fc037808f02020452041c0831ca5023e03781153266000c023808f007a01c407280f11bc204d473040f180de00f4734408f807a01bc022808f1c8d0396037803f007a398a037c0e500de03c40f295a9004e00fc072851f08ce06ac914848681e30394037803f0a3e03c40f28003004e666422e9975200103c601f806f01ca147c001804700e2079484d8135212503960a3806fa52e56a4001804500de023c84080f320f1023e01f97ba80df1744bcf80e4807f04ac0378115007a64cc18a80f1007e22d493680251bc23984735846b2de622a440b92b100f100fe078806f022a04ac18a84430ba264cc23c803d0006011c0388e691bc239846068635004e16e404782892c6217742b885810afe1e5420c84151c3239ac553803f2ce66014ba340f1825601bc08a8315088a0c9c23c98f52b8a33045eb84d3099a17bc0a6406f80de11740018047055e063c078406f8256000c948806f0bd6192c94a810905020634013846b0bda205c84987d321390636001818f25223b12037c12b2522063c23c80710006011c157806f31064aa40f290932136323431a85b9011e17742bf8419082a42740c69647288213341ae828280df000c02382af014e01aca59806f088a50bc20741e580063b120c7c12b2bd22114bc997c0825700f40228e472b3e04ac0a3c625027f000c02382af191d04ae01e80450256391a01cc039300a5962095d5a9025604fa079d62908d201c431a8003008a31f463c84970c925f3c7d2805f01e504ae313884501cb11642e8822b081601cc117826704ae1c4c07284bd0a7a123cb2c8037002d00f60a381e500c2063c01e8003008e01c413f801900ca202c40b804502564e1c86341e588fe018408a86ed031e000c023807104fe0064032880b102e018401e80450256316c85f81e50c921aa40ff418f831e051e001804700e209fc00c8065101a22ac405915d102615b40308115007a17fc02282af0ca207b42b8844f002a31a42a186a9218e32c4860946d2a9a051c2bd83c10b4e1d841408309237a1154ada97231eae12ac25883d11f724a7c276982483db011492f84868357000c02382af00e219441cc80830c81063e001804700e209fc00c8065101a22ac0308115007a01142e8818f0356125c4228cb1067a42fc2c0964302d610d4bb284088357063c03081150ba200f40e081ab0b1a49f4928969b2b6a612490b848b062e4b2a0d5c18f00c204542e8803d0356101a0f2c003008e01c462990c88357000c023807100320114221891b2192314c85f418f80c204542e88003008e01c413f801900ca2034455803d0bfe01140c790c72c0a19240f6418f8006011c038827f0032019440688ab102623442b680450306070431a946d2a9a58140a384690dee15c41428407031e4d5c553403d80e2000c0238115035600f40f283152dda11142de822883cb00f40018047035604540389345101a22ac4058817270e5814c9985191dd100f60018047035601c408a81e5062a111419384432dda1744c99847931ea4d14405881704fe006411488b50bd64e6c109803d08d6316c9a38cb30ae206741408aa712324d343d68c6926ea4c54a43862c84534d1440588171de24c6c65942138bd611e4c7a8c2b1dd22bd462981091de507960388003008e17fc18a846f028d06ae08a97b7022a571401d80710006011c9a2881310b609fc1579997099a0a0415c824532661744b7684a7002d04560018607000638dc0388003008e04540d593451016205c84d8ec503a34ac465941aba68a202c40b93871d89051e13f8de9268a204c2b6954d0dee234442d8045021e0ae4123818e822b051c0018114828f051c001804700e20abc0549505050238dc0c49344831f23942f24147800638dc038863508d219dc01d847d0006011c32882af00324d1413f953924d6204c0c485710ec223441408cc1332e25e42ee867d0f2a1f0400a928d0d750456135909a80e3011408a80711b3104560388115060d04fe0018606822b4f74038959e820f17ac57a86a902120052069c4872c0a11ac69d407180e236ec9ee80d2820b000c02382af015208e2069c0031b1501f6160909480e3000c02382af00e201f406986870c4a029a074c47901d261242b392db099a66f2078c073031e01ba03ec07d045201f45ee800301e208cc84c40f180e211cc069c003213201f60388003008e0abc21380712f260202020c003008e0abc22a804080e301f4038822880fb4f7458680718006011c038807d2132399cc9980f1020a442400c846b01a6))) (q (ReplayFast.packedGroup 6 0xc422803d014a01ba06bc003006a11e420b84d324e2211401e8261288608ac2cf85d10bf2089c18680d58a5e04c2067c0712491019e3288003055e019c02880d5055e01440678067040619448a580a30b4e00543de85650b2e121c455923530f61d8494880d6819f014403382af0ca2000c06780d5814a034e15480d4819f019c0288203055e1944aed8499014600543de85650b2e033c77d9127205e06a41e340cf8eca5bcc455947b118a65b2051c0032bb6452c01a86b9019e185402b91bf2efd01fe0018cc12b8a00d435c986500fd014600195c5108a0142047d1bf00ad01fe30a866500ad01c60e582a32605019e0018845007a0abc0378067014901be0018479006a105c26993ad3252490c288840880cf000c032c479108a00d420b8051806a03648d087e10c1e499a023c6350b0a019ccdd88130ada2344c06867d0d021bdc1d08743125a5a72020c8711cc100feb36816b2aa100f601a8479082e133493880d908b2452caed859f0e1e131c3754003807e000c01e8d8a807f00f40228d99007e119c01e8db70082115401f84630d820142020c03f08d6014401e804103ea0404c1e8134808300fc233803d1b6e010401f846b007a34c4c1e8050808300fc0288003008e03cc030803d055e02a402093390401010607980610006011c15780a9007e11ac028803d00824ce46994041807e11ac01e8d3101e601840018047055e02a401f8437086a01c413f803d007662ec6aa955100cd00fe022803d1b3201440018047055e01c4328847b00ca01fc020845500de051c01f808f002901be037804180fe0194079803d03ea01040828db4808300f46da8003008e01c4079827f00ce202c8ae805108f663d4164804100ca04d401e81f500fe15c403082af014619dc2bf8beb1b7e1e9c9b58d5f09a206742b48aa709a60f5410f822101a635249ad869f1579034e070840480ff0194028847b02561bb4080406580a211ec07980610006011c1578041014601c4328806500fe1154376803f06f6192c287813733ca13e400a8aeb0a4625048d887cc80ff0104243807f0702014203fc003008e01c4079827f11562034028803d1abe4e0c1948d3280cb000c023807101e654e400f80010082014401e884500ca01bc0698bd300fd034e01e91bd1a5266646a6406f83860142032c003008e01c4079827f090e22ac40680672a72000401e8d5500ca110c28085050a0601bc6998d7333323702037c8450006011c03880f304fe121c455880d00ce014401e96d9044a2f4c0774065807a000c023807104fe121c455880d00ce3554a9c801f00ca54ac6a540658006011c0389539003e09fc01e96d910f90106022803d1b320144079806104d60104032806f00a200ec01e925b03e901be02880f300c2000c02382af108a04ac080927d04810196028826b01e6018402080650006011c03880f304fe121c455880d2a722f5c00f97930076014401e806f1abe4e0c3f08d4a80df00ec45b40658006011c079805100c201ba028c0f300a20454001804700e212b409a4051808a00f46cc8051022a034c01e8003008e0abc03886512f2601940fa8147002a115463486b90d7660b426540658006011c079847d01a6018415780710382665c1408065025a0e9c1e8880d0a0214da096c0f3020a0564bc9847d0ae200f4096925109ea062ca8784cd17966332096c03d1b69041601e816502da6142069c571008a00f40958d990902211407980610006011c15780a9007a5e4ca8292232b8a07141408561099a01940ac8d5508aa6714a8740658006011c038827f0312019a028c0510006011c079807104fe016c01e80d3115622a44069235102e530403280670002001c08294b71a7611ac01e80710006011c069827f00b622ac4068065000e52dc69d83592c9904160ac843b09be197c286810522f634a40da8d32820b354c0da8dc680a300f4c0781050006011c079804500e209fc01e82af2a72121c00f88ab115e203491a885b11a2019c0ac81730876197432f86f70ec214340c7847d2f262f5c028828103420632028c47d00760184ccb961700a2221c09640519b8201446a641a18006011c022807104fe0ae40878605177506366a9824b1b8d05ce001804700e203cca9c801f000e011402d803d296e2ffc6d18bfd1aa600ec3f041058006011c079804500e209fc01e8173086a10ec26f9539090e007c455880d246a019c32f850d031a063c21c81051a7d063e6a291bd1b3504160ac80f300c2000c02382af0152236401e95c5020a48fcb2e98b0831b05646af8d552a8e06d469f41738006011c079804500c2016c01e807102e614fc2339539000e007ca5b8d53020a368a0b9c0f300c2000c02382af015200f40c6980f02e5063601e8003008e01c40c6953908d25e2c6e681c51ad1063602d803d00e2001c00f94b71aa637349458d6882e7000c023805b007a01c4a9c8487000e22aca5b880d2a8e35ea079c0f3008a00f46cc417182be017a0a3c03d0af236da09fc7610a0e14ca079c0f3007a051c68d4135807a34c2095c03d0445040601e820a80bf11a431a805f2e02040208ac03d1b7904060d281a126b903cebdd803d1a36571423e803b08b2643c8a595db297e131c15e403d807a10c408a40f190d23aa201ec431007901be1579870807b01bc07880f300e2) (q (ReplayFast.packedGroup 6 0xc24033806d800600d4000934308b25ef4c64869480cf01d4001805100920c2401a80d900024d0c02fc845014a510c9b080ff06960322028d317000100f60228066800300f402290c70002000cc99806d0092115401a91bd080a101cc9d805f00a25bec052947f0d2a5dfa036c04500da00f4000800300e264cc130805f21b501c6036803d008a000c00085ff04c2431c02fc455237a101ccc285c500bd01b6001809f2faa060c01ec045007a01b4a1280010bae191419c406f8af64302036c20f0079017e02f96bf01fe0c342fc80ec80bf5dfc03793cc807b00f402f90c5000256a400091bd0006000401e805f326601b482586b900920c24b34854100e209fc7234071b20e2c2c08181e7337501b6380800080bf000c024800108aa00d48de8405080e64ecc9980512b520292028c47d01ca5eea01ec05100be0c2401e800304c2027c04a800103220f743a897290d6a1644c7d8123010a4a12033c003263e391a02fc05100060984b28800304c20764a0096692dd215040018cb12aad0146001800108aa1014203993b013e026a01fd6690a8100f6c998001808a00f485f804500020142003c27f007d0006022803d000600049cf805f27ba11a4001809500920c2439980072db2019c0368cc306a101b60018049061205ac324806d04fe0ea426f952b1f31019e001804906125b64324961b00ee09fc7ae405f800200f4001805f32f2000c04a9425273e302414a405f800665fc001809500921924184939f1812301c7279605115622a441a83510c1e3814180805e800300f400083e680a300f48634029a8060122004c17731c500069ee803d030600f4183803d00020c240018049013e1a1c022803d1daa011401e80010612000c024809f280200242b9857f04c232c486090c907d261f40dd983e801300f400083090006012404f9605115e22a4468805100ce000c130881700ba18d423487512e560a0435a93230bda55fc3de800d005200241d1874d035e13944984067ac0a22a440b88ab101a011427397ff0012001c4ad895127d2517435a858f1c950146b0288a9102e22ac91a84690006027ca00917304de0094c1b807905020b6c02899110b4e0b542c583e280a30114729961b1ec10006000803d008a01448278edd21ba11aca408fc12f9e5b6c7284051808a00f48628469008a00042c0803d2c0a18d445588af115220d4468930d00a21164033947b3192056402f8e9680cf1604b0288ab246a116431a92912296169cc88865b31921d9c3b186350b025814454817d08d2650c45788d1261a205c022885718963efc314851524ba526c2ef84e3034e228c497969c80a311a40228001007a014475996db1bb901460ec8001014a16042348045007a014435c80672db209fc246970900ed019e02e858112b652dc27184e52c0a11a4ca18635115e234498688a9102e22ac91a80451c4a300c7028e4d0c52526c2d585df034e1b341b1887f06aa2b1a028c1d901c6000a000c001007a060a000c00128ee000a000c03d08d216040228487115622a441a80011db637746118c252c3605ac02f82091d1100062348581090e22a440b804500065204028961b0e66000403c828104c25ec4b288f1080a3520402281d9108a000c60487091c0900f69ee807100ce03cc01e8051225e4494816808f00fe0932047c067007a03cc0388051225e034c835902d224a3be405292470146205c00a88a903f901c601e80f300ce000c0388061011e1bfc0f9408f811e01c4030806701e600f40288845000600d406c903503f640ec12e961b2c0a034c79788a9014a49ec4608521071d023e9ee858100e2018403380f3007a01444228003006a03640fd87332c36034cb218005014a22ac03f88c5106a005404797830e8e037424c8feb2ec23e32047c3511f0d01c603893dd00ce03cc01e8051000640d470f8ff920760974ce380a32c0a00c409e8eac80e34f740338051000601c474099c71e125204be78fea80e300f4079806700a2000c03899c700fe093473b4071807a019c02881fb0b0203cc24388ab118a034c0018071014a0a04aed80a309320054bdf83792f9e3f8a038c03d00ce01440fd858101e6000c0698487014a22acaed80a3118a126400a97bf0f7a165c5c280710892023c0ac816901aa05440e78ea1168d035674782891e7d023e4158b3503023f8a038d5db229600d493884172df6023a01ec06700a203bc88480ef00ce0144812810102d603bc001803508f2105c269806701e6211401e80d901c201c4bf5822701aa015a070c003006a11e420b84d324e202949d693613252490cc32840901c22a4a080c10101df000c01a8479082e1334033884501b203ba080c0670006211401e80511ccd03ce03380f28137025404d40ef88ae0ef42e0406f861a1502033c003006a036402491732802027c12c92ab26c20c6c18c80ed279a4504cb5840880a30144037820300ce19440798945090e22ac462923501a60294051801501de1ef483690671d723fd42cb879703522d1cad58baa81df194405180152bb61264077942b20e1034e069800281df19448a580a30b4e644400a409b806a026c07740f38006026c028803501df510c1308035044e03e406ac34101a9026e04d914b3276576a06bd421279900feb36880d115616042438435086e00fa037c05101ae) (ReplayFast.packedGroup 6 0xd4000847908324c9c2cf81ea812300f433b808303b2000c130804119be11ac00088ab1152203440b9245234207ac04986db0c9a024413b80b301720a047a5811700f5024e0018261006a11e448780770123000c130800103d6193413b9421052259a41924087a62e0352041c04100024004032800280ff1b943269533017d01ae0ec800100f90106043803d01362cbc022800304c2337c65896692ca25ba42a09556807b000c0208083009203740488093013a000c0208269007a020c024807f00d60c245fd8133072601142438ed91dae22ac46293b90b0d024600180830092010406e8090813b000c02082690106012401e807f0126038404e81a92c2622a440b957f0502089c13a837503bd0276070809d0005038600180dd0611027604e80dd856609a411380f701a70d042a0409d808a17848654093ab5201fa048c083010d02360008ec48107038403fc041000601445fd807f00920d6c022808332fa3772041c00300fe0124028804506b600f4020808d32fa0f5c1849613333206a407588b1004a394442593af16ce020a046c045000665f4725407f800601445fd8041007a023403f8de10122000c049833a812306a42bd800304de044cb0299991152009440b807b05026284b0288a9118222bc468863502260cecc80867d0122155a049d5111cd1023670c80510006010404f997d2419010601e800300822fec04680e1012602742159613115623140698c2d2b523bdc9dc80e71d19034e04e803d0082023407080930856584c4548817035255fc14095a901ba03ac06992952259037683480d3b01605f204ec041011a038408a409381c2000c5fd809d08563bf4ad48092813b000c024842b2065024e89194810d450236c81804080ff00f4731406b80060abc02480010612011483d9613115620d4ad4809302020234bf88f4300d652440c08fa4808300f4000800300820abc024884500a20114ad488bd00fe0234121809d01fa1ae203fd5a90002017c072909280bf000c025c2af01a50106000805101c2075a01ec041007a038c02f80af07de000c06e804b01de03c403f803508f2544420c85dd01e63bc41d4819881e711aca409643115e234431497cf1fad01fe0228ed5008a01fa078c041007a038c02f800300920d6ccbe833a81df03740258041007a038c02f80af000603bc1f3803508f2544420c85dd1dd2442c31a94832f9e3f3a077c03d1cc1012e06e8041007a038c02f905b01de021c00183ef0bfe012c1d497cf1f3503be0208e2681bb010401e80e300be02bc0018049061200d423c95110832177407780dd01e603c4754830908f2000c01a84190bba54442358487115e2344314902681e30fbc078805d08d6409c31a828901ea227a079c0030082040a06ec0030092407a02fc0030092211400080dd00be120402282432cf2014202fc0030092021400080a300be03cc080803508f2544420c85dd02560adcb0288ab106a22a40008c1f2f9e05c474a412b800211aca408487115e234431485a481e7000400183091d4a00d423c951108d6106480484870bba03ca02fc00300920294cbe805e81e75d0431440e38082038c0578115025604b42159591290203ca096d90301c504ae01e857701c50456001810580920cd2081c0491c310406022800103f1038e0018001008a038c1d281dd0d19038e01e804101c60374072805081e75f3c7e940ef800601247f940e580023b14a4097cf1f51034e02480d281c7000400180492001008e250802280830104070c4410005024e000809281bb00048494085800249d2020c00300a20fbc06e8095007a01040428e61241a378470c84792a2211ac9388e690bba18d4b0283a9115e382446897f70d0103760228003010a5ddc723403dab5200f206ac0012135034e00090008147000481f409b808a023e0009076807b023c01e884500060cec01a8479121e0214cbe85a1014a49c426684d30bde17a40a6408fab52000c01e8845067600d423c890f010a0acc2d09271099a134c2f785e92cb659a40988325032e0bec1e5838c810b640c028407786360c7c10893cd045501c613085e2807b000c000802b007a019601a988680bf000426a4051800238da003c41f217d0006000800300a2012400387db0006014402488450002019401a82c92686036426684d3000e453403b40078002001c02f813a80cf13343bb83db0ff61fe42ad807080cb081c003c00300ce000402880490fb6000c0288049000e01940334077864a49ec0364071aa3a4c0a036d1a12ac602fa033c003000e00d4000934300a201244228067288603fc052806c800f000c042805100920c240388007008a42fc000807700a201140018049108a32c419e40858006000419d952500ef011476a805f8006017c0288049006a01d4000884500ce02949a1944301fe01b69b0834b01b20322033c47b24e217c401a934308b2452caed82bd046216c48df96711271017e103800300020144024807500be01840528067006a4d0c9d680ff26c20d2c06c88450191019e02f8067008a01b40388007217d01b602f8067008a11ac02880012096192cb4d90c100de1a6cccc405f80ee01b40008077000601d401a80d926860144024805e80ef019c022833b00ee01fea4097cf1f7101de02295a9217d01c602280512095019e00180510092)))) (q (q (ReplayFast.packedGroup 6 0x3c600090e681df000482940eb800243c2073c00121dd039600090ec81c7000487e40e18002405a06ec00121c5036e000908c81b3000484440d78002422a06ac0012109034e0008c3c81a300047b340cf80023d9205cc0011be5028e0008f6e813b0004793409b800230ea04ac0011e6d024e0008f6281230004847408f800243a2046c0011b61021e0009054810b00047e34083800243aa03fc001198901f60008cc880ef0004789407180023f32037c0011f6d01b6000905680d700048724067800243da032c0012031017e0008e4480af00048594051800242c2027c0011b4d012e0008d7c808f00045f240458002396a01ec0011dbd00ce2c684f502f206cc0dc821a80570004870400780024142002c0012025000e72a80018002001cb7080028003001c044803308d2011c002802b0042012c00087330aed0006023804500060abc000803d005e0e9406c847d00a1012e00182af020900ae0028003005665ecc81402b808e0abc0158007011254fc8e3814f044e37841ba924c807b00140159590800b11a4000804f00c20114025803d0486017c02b84871156203441a924500ca018c00280070ca22f7400080032a7e111c1a98f49277601fa02fc047009e011401e804b055e017c455880d248a000412180070006111c028847d1e85017e01e804b000e5814292806a8097000c025804680a3001c3288bdd02aa06f2027c003000e0144cbc803c808f00040eb8047000600ac04a9590808f000c04a803d80560232019c001047500ae00380032dc2000400380890476000c00396e1008e00ac019804f000e00f40b08758807b011c01e905e808f10ac0274033808e01d401e802b03b20294001803300ce0cea027c075007a00ac0ec805f00c202940368033800601d4003865117ba02248e3814f0c16089c156831f064200cc297804e80db01d401e802b03b2017c03080a5008a000c0478067806a00f401581d9000601d40038089238e59a40a7866280bf011c028405780020522023c007249a00f403a80892a7e471c1ba814f044d00f600180072dc200f402380070006549c130802b008a076423580750002017c03383a50aee00d4aa294431016015c40b915d24e6130c7e940678856011a02fc047007a001c001952704c200ac02281d900ea000421583a519d600d4a21805704aa446c171815d045a3f4a02bc10d19d607640038089010601dcbee40478056000c0039527007a011c032846b00be4ecc02b406583b2001c3288bdd0002000c0b58aaf0d92324406d405f80560004bad909280af22ac454880d102e4ae40314047807a00ac02380011932011483e846b000e19445ee80032a7e471c14891a106a60a04009966b1f5d011e00380450112000c322932701ae011c01a91a12e4a48fc20d4047800231fc023403d8006001ca9387f1085600f2023c00708b6000c130865117ba471c99381d505220a3c8cc84930596076a015c02b000e000c226842b00024004015c001000600ac0238065000e000cb7097c6808f0004001802b00ca026a01ec00100061824003c03d008e000c00382af0092011406e90c4807b001cc3c803c808f001c023906080ab067ca1b4047807a000c215800700024c240389116808306a4465403d800e000484c4007807a0104023800317f6001c03080551b5265f403880a480ab01040018bfb000e5642023c00100062cbc01540418006010401e800700020234023805501a2026a02ac0030bfe017c000804504860abc0248845013611f415985a1198203fc2ee805500ae01f40678f4680af17fc0018cc10bba0154000804504860abc0248845010d011e01e8041000e0234023805700020114121806f0005015e001802f00020114121805f013611f41578049108a09fc922816710262044406885b109222acb09909521364534036872b213a5714660960705921e9c26983252fd6015c1a7806680db00040608003010a1614849909d111a0cbc0e484cd00d9011e01e8041000e011c0464087ac0a22ac406954700fe0d44001407f8002000c3078f0e808f000c02f804700020114121806f855e012442283511e8d011e13f84692db20114000801f02ce54e41d2857b1982177402340558c6a11a4022827f0006010c00f924502ce54e4935881303ee15ec4688433021e19f444d828733b1010600080070006023404a903e800f00f4235804104fe021c010842b1fa254e4409880b10b6205c010800300ea01841578049014a2114235800101225b64394807f000e00d4cbe80d92886015439691190aee046444680fb25f25faa003c0450002637c037800707490246001830932fa408a043c0410122021c04d8003006a11ec48782af009221143f18002812300f4020827f08d6017cb6c8003013600d403a8061055e01240528001010e02442c2909300fa4274975888c812300f4020827f08d60ca42434087807a0104001807500c20abc02480a5013665f435c82d880ff0a24a4d81e30575001e0038143312d010601e807500c2000c020807f00920294cbe8851014601fe001804100e201fa041cf75221e1cb442f407f80060984b28803d000601040418b2f00ea00d403094430006098400091a103d603e403f408380060104041807185665ddc130822700e2034a041c0870106076402080010122581403e800304c2) (q (ReplayFast.packedGroup 6 0x3f407b85cb005a0004049816d2a960a2c3568640806b14940248033809e5fe401585cb01fa03dc322953f238e0a8c1a9802d012654c4405959f22ba5714660832726b61334269969302060be4998402d84ca00dc0c24023805a007698b80070046000c13f80350092013c02b802300064c5c00380350092013c9a2880b102e204c2b6864b0066017cb4d802b00a64ac400e405388fe020c3d3805280bf008c0019317000e00d4024804f268a202c40b80dd25624fe201ad317000e008c001827f0c9600cc0028035009e009c9a2880b102e50ec06e847f2d3600ac97b80830f4e014c02bc06b2562465a029c08301fa03dc32586510066041c354881d00a100d60028023262e01d405280fd01ee00cc0298051006a1f840a340538046000c98b800704fe04740aa4023806618940199295054a4c5c07e80f700ea0c4c8a585c52f9e66ac3278cbb2cd2053c0118541264a02ec085401d84fe00746ff404182be01da019c0d500230044016c08901e10046019801101ee03f40168b2f0092013c217811f00d500b607e80f700660084030802d002201d40029317000e0294afa88131016216c40b804100d610bc027803500a6048409480c88083192c13f802d2a2217ac02796cd01ba042404192b12e4100ce0198153055e00b400880f701fa000c0248187009e10bc03585eb0082188407f8187252a0a84152959d024e0bdc17c9860808300b42f580fd01ee11ec00882c902de04b415281268067054c157801100ea000c01980a72fe100ce07e80f7005a00448d0929501660fb2016c02d01aa4c5c0249890805b0144016800501aa000c010943902065c24008402d80820014028802d08e203541f7801100ae040ca6c802b00660d2202bc01101aa03f407b807529ae052428081c708460314027404581aa4aeca8f4041800a0144016847101aa004403a80dd0082000c0109439018e040c136802a8083004400280dd035201d4a6c802b2442064cbe7814d02be040a019d8270269008e97c85490399004604480d5002203c200ec437272900460498011004610bc03540118046004403080410086015c597994501ee001c21180510bd603fc00e802b000201140a88082803b007459780072bea202c8ae8817004e010c2c6803307a2040c0569689033a064410d405780460044030804300ea0284002812f0226108cc47918f000e09fc53e401180ae0104011801d00be000c21180510d6e00ac00085eb116a00440a880830eca05d408180ad09ce058c42183bf0b4e0bb4117405f808601d400180050d6e000425d814280af008c211918f00a1011613f821680830364011801d004e011402080d1019e11d498b82d1012a01dc13f815b1bfd010602280d900460104597805701ca021c03384a104fe022c10b80e280af50fc01540458046011402b842f01f1015e01183ef008a034406c80cf09c211d404d80d3004e4c5c04580a30aea015c03b95b7035a53ac40c881b0c6e18e446288cf2856154c2aa849b093e1e6c48088a3117621ec1ab8f0b0162108c2644057808a5f3c05c404581ba03640118153085e015c02280e72f9e052c0424057804e010c211802b055e022c23a84a10c96015cbe7805f08f617ac09682812aba01e40388819118a50aa02fc06f153a45aa02bc4e100be03ec23d85eb273615d4a1584c50262230a020c0dd01b2008c211805700824e6c0158fab0009015e021842f2f560194073847b02c9010624b80570222010206cc093004610bc035802301b205c407080dd04fe66942d7819d084601440ca931d0205038601180d902e20abc045801d2bea204c42d827f0086045c07080e32e42074c140847b0bd604b208bc01d02e257d4405881704fe16bc9fc8281022d05c60b88b2f000d05c601380052cde0372096c64b04fa04b43504153a62e001a011c04f01aa054c0108023262e0124078800700a2001413f943905e2040c0adc2810c96580a08bc64b2c06045a0a9d31701b2024c0118049000a0144325929504f60a041a99165103220d4448815b0702054c210808482b702b40ad95b882a709a411585a726d200aa09ec05d09ce067c21e4117827a045a079c0f30205008e0119317009e018403a8049014a00d4337944280474c5c02795110092008c0a94165a93e4e42011c0f100d6024c06a80050b5a008c0aac3810205054e01580d9ab52000a033c0d9085e019a0a8c64b021103ae0dc82af1fee03aa08fc11f2c8e0322096c12d23b5053eb3480c8829b073c2ca8b18829311742858270828f00d433793ac8287029c097811514fd031605a817b018a4cf447697c9264a14ba09ec19f2d1d04ee13d995104e904de11384c32c7a60ca09ac5b310325322099c6e5228104c623a823e825b02240454125989a0812087c5130c1d04062898350812f33bc04b4031855e00c207fc31b042103ce250852881df0594092945c81d714040df96e6809703fc08080ef019a03aa023c04b008e043c06680f28233027c01a8119087e110c12c815303dd045e08b80e081af035c59780f482574684a9f83690025046626e8406800300043d4411580021a92089c0013051043e0008be2821b000488041058002334a081c0011f8504060008cd081ff000466640fd8002331a07dc0011cbd03e60008f6881ef000466540f5800243fa079c0011b5d) (ReplayFast.packedGroup 6 0x2414480f104fe37fc6a480f1003a23ac2d3802926a2007423b828904fe37fc15780111b1600947e84029803a004400a800901e200ac049863500520014cc098cf020500a600e8011009e006431a8009012611dc00a91b702065174077880b06a6205c621933e804b00740088be917da02646bf402384c604da010d7090205007e01080548023002404998b30021005e0049709012500460048075003e0ffc00880230126023c0248007000a058408180b5002d008e00e801f000e03c414484770042008c38d807f0199008e7e895412e21007e00e800700920024049807d00fe035400293dd01e223ac13f80990b4e59b49a8802a802f471c3058017047a0ab200ac04f002a006c06e80fd01ee0354b84864f1906007a00ac01b01ba0054b84801f803200acaeb8102802b03740048093003a005400c8027313e0abc33b80232ec6007a011c027055e0fbc33b807529d618cc106401f80ea315462b8fd5111605140bf401b8012024a00ac0090126005400299a72ec6040a00ac3ff01ee001c59780f1099e1abcbfc400980460024002808f08ee4914409880b11a2205c00a80f1003e0a04012801b2f62040a012c00900ea03040308025004e013c01f9442803f008c047863508ee01e48b294bd004a014406e84790832177434040158012001400a802b01be040c922880b102e008c047847701ee03f49d9933f22ca013c0958050802b0024002801501aa059c011808f08b6191400f8051084200b403593b5000d007eb9280dd334e587c0814015a7ba005200dc167003e015200ac0f10046023c00a800908ee18d400292453302202c081881702fa037400d850101ee03f423b83632f620a0403d9165033a01440ab97d101da02f413d813b25b211142e684068037002400292451016205c02797f7267d005607e80f70056115432799272659002600d801d00120054014802b2a62202c40b938729ce001a014c01b003a002400a8027003e00a4003989f01e21724b8d40298036539c004401b8012005400d802f000e00a4acf402f81aa007400a8027003e45ecc4f881901e2203439d952c8053035459780f10d5e0954b92804d0105006e06a801d08ee005401595311016205c9c3933f000e0a0459791c701e1002600e806b002a10a400482891fee11dc00d8281002a007cbd8827704ea0f44319844508a20d4c0818051334a03bc9d180dd005606742c680e8803700249d9800900460054013801f0052006c217809080370054144800700362cbc06a4029804603d406b810d313e01b200dc42f01b5002600a801d08ee4cfc40c880d003603c400a9531004e007cc4f80631fee0f440148009009500a607b812480130f7408297b10012616c14782f50a8d0076011808e8037005402193dd2ff100560278015003600a406a40158036007c00e8677002a03c406a804f005e020c07b8635055e3fdc23b867701820174018802b006a0464019805111ea0fc406185b309c2040c07580dc806b03dc1578ff70ed900ce07b82af1fee19dc060806b02320144cb182810ea100c61f4809f055e3fdc22a81910b2263ecacd812309961e2410f99e12cee13e4a7287fa805f19dc3de83dd01ee0abc7fb876d0d6a588200ec0f1003a023a00dc04f00360122016cc592531006e13080f7165e03c404f801b055e3fdc04f916909260f8c16a879131d5006e015816d00b24b7411540158092011c046401382d20102000c03d0002023c0098005002a03c4afe801a802b4ef40004013800203dc04b40018002000cad4802d000a00040018015015e035422c800700e65eb40ac804f005e5f3ccd58103012604bc08a801309024a44035842904920144584803b061e005c93380bf02661072017d2910d7100b600a80af01aa00043138002802b000400180f70101004e06e92212922068c9694001800e03f407b808f0002194413f80af01aa004c2408015006200b401784f524fa1154283854b002e102c05e80b70b4e5a1ccdd403189ea1154003827f0c6a03f407b80490b1a013c00c813f24d5005600980010ca2001c13f808f00c203dc0158015000a05acb3688130ada51b42d380310202043c115819b04d21ae4592403181fa03dc05494a900710056015800704fe18d4024804f00324d149358813101e1d942b6885b104a51b42d380830ec207640159869189208ac11781031e2a024c12282ed09ce01a405682bf0272032a009c0010ca202bc06a8007011e03740098005002a00acc9986b900621ef43cb857d03e100b613f802d009d00560038013000a03740008651015e035413f92f70cfe005424c96ed0d71004e0008651015e0354024804f002600ac003827f011e00b69a288130ada1c04a364013800e000413f808f268a204c2b6946d0b4e18d400c926b10160374328805b0eca5b1c00a805104566194660400181e24f740788001005a001406a80fd01ee1494a9f91c700560eb4aa2880b101e20448ae8825231200cc0178447002e024c00980f280671494019402d8002001406a802101e203740168035005e03f407b953f238e0eb400b80ab0026579c081403581ee013c3d2806b08520854028402d81ba035407e80f70056488427099c10126111ccfc802c800303c4024804f00025c6c2e5824f00d610a4660805080030124bfc80d501e200d406e802b09c2))) (q (q (ReplayFast.packedGroup 3 0x1402480188017139c31a8477026a0c44005883b31a9005600d8005002a32dc078401b803a001c04997cf020602b40cf98d522b6526a00ac007002a0124be78103003a139c3128019809e0b5c06a4015802a005ebe78102802b001c00e8635051211dc00a809d00230044006800f801e513200ac01d0c6a11dc002813d001a24ca008c19f0b66046a004c0170206004402780270012024c00d801d08ee005400c802b2e86001400f802c8033005c0818011009e006400d801d08ee0784a2e401b81e2006c0128029003a11dc008804f000e009c8de80d5165e0014010801f82ba007a016d1bd01a9009600e84770022) (ReplayFast.packedGroup 2 0x51dc0788635001e04f4081400f87de0352006c0930017001400e800f0016040c0068011000e01cc22c8043055e3fdc07b804500a2008cbfc4011800e52c4027400fa94a03c2006c17b0206529400e80f10017002c0068477001e002a003d7cf002a529407880153356040c003801d09ce11dc31a82890022)) (q (ReplayFast.packedGroup 1 0x56a40048002800b002400180072e6e001400697cf0016007423b8013001e005c27380ad033e050441c881b268e013a007d7cf001a001c00e84772a4e) (ReplayFast.packedGroup 0 0x24a5c001803c80030004001c0050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40931 : (runProg 6 (evenMask 217) (s40931,get4 s40931 0) p40931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h66 h82 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3316,(R (R Z7446 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z811,Z4448,Z811,Z811⟩,⟨(R u36 Z1726 36),Z6064,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2649,Z6920,Z2649,Z2649⟩⟩,⟨⟨Z336,Z3613,Z7739,Z336⟩,⟨Z1148,(R Z4744 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1999 101),(R Z6537 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2829 u56 56),Z7034,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3835,(R Z7813 u104 104),(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),(R Z4902 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),Z6672,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2973 121),Z7166,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4116,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1545 94),(R Z5508 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2450,Z6823,Z2450,Z2450⟩,⟨Z3196,Z7280,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R (R Z7469 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z828,Z4532,Z828,Z828⟩,⟨(R u36 Z1821 36),Z6132,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2684,Z6944,Z2684,Z2684⟩⟩,⟨⟨(R Z401 u104 104),Z3663,Z7755,(R Z401 u104 104)⟩,⟨(R u85 Z1187 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2135,Z6568,Z2135,Z2135⟩,⟨Z2858,Z7065,Z2858,Z2858⟩⟩,⟨⟨Z593,Z3875,(R (R Z7832 u44 44) u108 108),Z593⟩,⟨(R u91 Z1391 91),(R Z5093 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,Z6727,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7190,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z727,Z4184,Z727,Z727⟩,⟨(R u27 Z1571 27),(R Z5819 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z6853,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3239,Z7340,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z7646,Z139⟩,⟨(R u91 Z982 91),Z4624,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1890 101),(R (R Z6207 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z6999,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z459,Z3739,(R (R Z7777 u44 44) u108 108),Z459⟩,⟨Z1232,(R Z4840 u8 8),Z1232,Z1232⟩,⟨Z2168,Z6590,Z2168,Z2168⟩,⟨(R u57 Z2915 57),Z7128,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z640,(R Z3996 u8 8),Z640,Z640⟩,⟨(R u91 Z1423 91),(R Z5204 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,Z6752,Z2383,Z2383⟩,⟨Z3105,Z7236,Z3105,Z3105⟩⟩,⟨⟨Z759,Z4280,Z759,Z759⟩,⟨Z1626,(R Z5871 u56 56),Z1626,Z1626⟩,⟨Z2573,Z6869,Z2573,Z2573⟩,⟨Z3267,Z7368,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z247,Z3564,(R (R Z7670 u44 44) u108 108),Z247⟩,⟨(R u82 Z1027 82),(R Z4680 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1957 u104 104),Z6312,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7016 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z498,Z3783,(R (R (R Z7797 u44 44) u104 104) u108 108),Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4876 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z6631 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),(R Z7146 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z676,(R Z4044 u8 8),Z676,Z676⟩,⟨(R u94 Z1477 94),(R (R Z5460 u56 56) u86 86),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2421,Z6773,Z2421,Z2421⟩,⟨Z3158,Z7264,Z3158,Z3158⟩⟩,⟨⟨Z784,(R Z4364 u86 86),Z784,Z784⟩,⟨(R u94 Z1648 94),Z5996,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2600,(R (R Z6894 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3298,Z7388,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3353,Z7451,(R u1 Z8 1)⟩,⟨Z815,Z4464,Z815,Z815⟩,⟨(R (R Z1762 u66 66) u100 100),Z6068,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2656,(R (R Z6925 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R Z350 u69 69),Z3618,(R Z7743 u104 104),(R Z350 u69 69)⟩,⟨Z1158,(R (R Z4753 u8 8) u86 86),Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z6542 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2837,Z7044,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z558 91),Z3854,(R (R Z7820 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),(R Z4948 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z6688,Z2329,Z2329⟩,⟨(R u121 Z2977 121),Z7170,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4132 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5634 u56 56),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2461 u44 44),(R Z6840 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u94 Z3200 94),Z7285,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3420,Z7474,(R u1 Z99 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),Z4544,(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u36 Z1828 36),(R Z6140 u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2695,Z6976,Z2695,Z2695⟩⟩,⟨⟨(R Z405 u104 104),Z3689,Z7762,(R Z405 u104 104)⟩,⟨Z1193,(R (R Z4784 u8 8) u86 86),Z1193,Z1193⟩,⟨(R Z2141 u44 44),(R Z6572 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2890,(R (R Z7075 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z605,Z3880,Z7836,Z605⟩,⟨(R u27 Z1395 27),Z5108,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z6731,Z2367,Z2367⟩,⟨(R Z3073 u44 44),(R (R Z7195 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z733,Z4220,Z733,Z733⟩,⟨(R u91 Z1585 91),(R Z5848 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2547,(R Z6857 u104 104),Z2547,Z2547⟩,⟨Z3246,(R (R Z7355 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z172,Z3472,(R Z7652 u104 104),Z172⟩,⟨Z1008,Z4640,Z1008,Z1008⟩,⟨(R u101 Z1895 101),Z6256,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2740 101),Z7003,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z478,Z3746,(R (R Z7781 u44 44) u108 108),Z478⟩,⟨Z1236,(R Z4846 u8 8),Z1236,Z1236⟩,⟨(R Z2194 u44 44),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2926 57),Z7132,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z647,(R Z4008 u8 8),Z647,Z647⟩,⟨(R u91 Z1427 91),(R Z5308 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R (R Z6757 u44 44) u108 108),Z2392,Z2392⟩,⟨(R u57 Z3112 57),Z7251,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4296,Z768,Z768⟩,⟨Z1631,Z5961,Z1631,Z1631⟩,⟨Z2579,Z6874,Z2579,Z2579⟩,⟨Z3274,(R Z7374 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3570,Z7674,(R Z272 u38 38)⟩,⟨(R u82 Z1031 82),(R Z4696 u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1961 37),(R (R Z6322 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2796,(R (R Z7020 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R Z507 u66 66),Z3792,(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z507 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4884 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z6639 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2944 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z684,Z4060,Z684,Z684⟩,⟨(R u85 Z1487 85),(R Z5474 u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,Z6777,Z2431,Z2431⟩,⟨(R Z3180 u30 30),(R Z7268 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z793,Z4388,Z793,Z793⟩,⟨Z1652,(R (R Z6001 u44 44) u108 108),Z1652,Z1652⟩,⟨Z2623,Z6901,Z2623,Z2623⟩,⟨Z3303,Z7394,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z7455,(R u65 Z25 65)⟩,⟨Z819,Z4488,Z819,Z819⟩,⟨Z1791,Z6084,Z1791,Z1791⟩,⟨(R u36 Z2663 36),Z6930,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z382,Z3633,(R Z7747 u104 104),Z382⟩,⟨(R u85 Z1176 85),(R Z4762 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2102 121),Z6548,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2842,Z7051,Z2842,Z2842⟩⟩,⟨⟨Z576,Z3861,(R (R Z7824 u44 44) u108 108),Z576⟩,⟨(R u91 Z1382 91),(R Z5038 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,Z6716,Z2342,Z2342⟩,⟨(R u121 Z2981 121),Z7179,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4156,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1554 27),Z5735,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,Z6844,Z2477,Z2477⟩,⟨(R u94 Z3204 94),Z7298,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,Z7478,(R u65 Z116 65)⟩,⟨Z936,Z4593,Z936,Z936⟩,⟨(R u36 Z1837 36),Z6194,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2699 u100 100),Z6981,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z417 1),Z3696,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u1 Z417 1)⟩,⟨Z1202,(R (R Z4805 u8 8) u86 86),Z1202,Z1202⟩,⟨Z2160,(R (R Z6576 u44 44) u108 108),Z2160,Z2160⟩,⟨Z2900,Z7108,Z2900,Z2900⟩⟩,⟨⟨(R Z614 u108 108),Z3885,Z7844,(R Z614 u108 108)⟩,⟨(R u27 Z1399 27),(R Z5168 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R (R Z6741 u44 44) u108 108),Z2374,Z2374⟩,⟨(R Z3077 u44 44),Z7200,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z749,(R Z4240 u56 56),Z749,Z749⟩,⟨(R u91 Z1592 91),Z5852,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2562,(R Z6861 u104 104),Z2562,Z2562⟩,⟨Z3257,Z7359,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3512,(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z188 u66 66)⟩,⟨Z1014,Z4656,Z1014,Z1014⟩,⟨(R u101 Z1901 101),(R Z6264 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z7007,Z2753,Z2753⟩⟩,⟨⟨Z483,Z3756,Z7786,Z483⟩,⟨Z1246,(R Z4856 u8 8),Z1246,Z1246⟩,⟨Z2211,(R Z6607 u104 104),Z2211,Z2211⟩,⟨(R u121 Z2931 121),Z7136,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4023 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1446,Z5403,Z1446,Z1446⟩,⟨Z2403,Z6761,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z7255,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z773,Z4312,Z773,Z773⟩,⟨Z1640,Z5970,Z1640,Z1640⟩,⟨(R u82 Z2583 82),Z6878,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3283,(R (R Z7378 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z3577,Z7680,(R (R Z297 u69 69) u86 86)⟩,⟨Z1035,(R Z4712 u56 56),Z1035,Z1035⟩,⟨(R u37 Z1971 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2803 u86 86),Z7024,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z512,Z3817,(R Z7805 u104 104),Z512⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z4888 u8 8),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u37 Z2296 37),(R (R Z6643 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2948 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z695 u30 30),Z4080,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1529 94),(R (R Z5490 u56 56) u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2435,(R (R Z6786 u44 44) u108 108),Z2435,Z2435⟩,⟨(R Z3184 u30 30),(R (R Z7272 u44 44) u108 108),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4408 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6005,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,Z6908,Z2632,Z2632⟩,⟨Z3308,(R Z7426 u104 104),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3384,(R Z7464 u104 104),(R u1 Z36 1)⟩,⟨Z823,Z4508,Z823,Z823⟩,⟨(R Z1814 u100 100),Z6124,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2677,(R (R Z6939 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z390,Z3642,(R (R Z7751 u44 44) u108 108),Z390⟩,⟨Z1182,(R Z4767 u8 8),Z1182,Z1182⟩,⟨Z2117,Z6556,Z2117,Z2117⟩,⟨Z2854,(R Z7060 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z588 u44 44),Z3866,(R (R Z7828 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u91 Z1387 91),Z5066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),(R Z6723 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7183,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u94 Z717 94),Z4172,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1564 27),(R Z5748 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6849 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3220,Z7334,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,Z7482,(R u65 Z126 65)⟩,⟨(R u91 Z967 91),(R Z4608 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1881 37),Z6200,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2708 37),Z6995,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3716,(R Z7773 u104 104),(R u65 Z443 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4810 u8 8) u86 86),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2164 u108 108),Z6585,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2908 u104 104),Z7112,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z618,(R Z3980 u8 8),Z7849,Z618⟩,⟨(R u27 Z1403 27),(R Z5187 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z6745,Z2379,Z2379⟩,⟨Z3100,(R (R Z7231 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z754,Z4260,Z754,Z754⟩,⟨Z1603,(R Z5858 u56 56),Z1603,Z1603⟩,⟨(R Z2567 u18 18),(R (R Z6865 u44 44) u108 108),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3262,(R (R Z7363 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),Z3546,(R Z7665 u104 104),(R (R Z193 u66 66) u100 100)⟩,⟨Z1021,Z4664,Z1021,Z1021⟩,⟨(R u101 Z1938 101),Z6270,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2771,(R Z7011 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z489,Z3763,Z7791,Z489⟩,⟨(R Z1251 u86 86),(R Z4870 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R Z2220 u108 108),(R Z6614 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),Z7140,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,(R (R Z4033 u8 8) u56 56),Z671,Z671⟩,⟨(R Z1470 u30 30),Z5409,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2414,Z6769,Z2414,Z2414⟩,⟨(R u121 Z3143 121),Z7259,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z777,(R Z4348 u86 86),Z777,Z777⟩,⟨(R u94 Z1644 94),Z5992,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u82 Z2587 82),Z6889,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3294,(R (R Z7382 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3591,Z7735,(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4728,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1995 101),Z6533,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2817,Z7029,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z541 91),Z3824,(R Z7809 u104 104),(R u91 Z541 91)⟩,⟨(R u82 Z1348 82),(R (R Z4898 u8 8) u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u101 Z2310 101),(R (R Z6652 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2952 57),Z7160,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z701,Z4104,Z701,Z701⟩,⟨(R u94 Z1536 94),(R (R Z5504 u56 56) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2443,Z6790,Z2443,Z2443⟩,⟨Z3192,(R (R Z7276 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z807,Z4424,Z807,Z807⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6016,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,Z6914,Z2642,Z2642⟩,⟨Z3312,Z7431,Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,Z7447,(R u1 Z4 1)⟩,⟨Z812,Z4452,Z812,Z812⟩,⟨(R Z1737 u38 38),Z6065,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2650 36),Z6922,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z347 u69 69),Z3614,Z7740,(R Z347 u69 69)⟩,⟨Z1154,(R (R Z4747 u8 8) u56 56),Z1154,Z1154⟩,⟨(R u101 Z2000 101),(R Z6538 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2830 u56 56),Z7037,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3837,(R Z7814 u104 104),(R u91 Z554 91)⟩,⟨(R u27 Z1372 27),(R Z4903 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2320 101),Z6684,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2974 121),Z7167,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z706,Z4120,Z706,Z706⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5528 u56 56),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2451,Z6825,Z2451,Z2451⟩,⟨(R u94 Z3197 94),Z7281,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R (R Z7470 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z829,Z4536,Z829,Z829⟩,⟨(R u36 Z1822 36),Z6135,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2686,Z6972,Z2686,Z2686⟩⟩,⟨⟨(R Z402 u104 104),Z3666,Z7756,(R Z402 u104 104)⟩,⟨(R u85 Z1188 85),(R Z4781 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2136,(R Z6569 u104 104),Z2136,Z2136⟩,⟨Z2886,Z7070,Z2886,Z2886⟩⟩,⟨⟨Z596,Z3876,Z7833,Z596⟩,⟨(R u91 Z1392 91),(R Z5095 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,Z6728,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7192,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,Z4188,Z728,Z728⟩,⟨(R u27 Z1572 27),(R Z5839 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),Z6854,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3240,Z7341,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z7647,Z141⟩,⟨(R Z985 u81 81),Z4628,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1891 101),Z6210,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z7000,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z471,Z3742,(R (R Z7778 u44 44) u108 108),Z471⟩,⟨Z1233,(R Z4842 u8 8),Z1233,Z1233⟩,⟨(R Z2169 u108 108),Z6592,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2916 57),(R Z7129 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z642,(R Z4000 u8 8),Z642,Z642⟩,⟨(R u91 Z1424 91),(R (R Z5218 u56 56) u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,Z6754,Z2385,Z2385⟩,⟨(R u57 Z3106 57),Z7248,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z760,Z4284,Z760,Z760⟩,⟨(R Z1627 u30 30),(R (R Z5927 u44 44) u108 108),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u82 Z2574 82),Z6870,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3268,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3566,(R (R Z7671 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1028 82),Z4684,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1958,Z6314,Z1958,Z1958⟩,⟨Z2784,(R (R Z7017 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z501,Z3784,(R (R (R Z7798 u44 44) u104 104) u108 108),Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4877 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),(R (R Z6636 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),(R Z7148 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z678,(R Z4048 u8 8),Z678,Z678⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5461 u86 86),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2427,Z6774,Z2427,Z2427⟩,⟨Z3166,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z787,(R Z4368 u86 86),Z787,Z787⟩,⟨Z1649,(R Z5997 u104 104),Z1649,Z1649⟩,⟨Z2616,Z6896,Z2616,Z2616⟩,⟨Z3299,Z7389,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,Z7452,(R u1 Z9 1)⟩,⟨Z816,Z4468,Z816,Z816⟩,⟨(R Z1763 u66 66),(R Z6072 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u36 Z2657 36),Z6926,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R Z352 u69 69),Z3619,(R Z7744 u104 104),(R Z352 u69 69)⟩,⟨Z1167,(R Z4757 u8 8),Z1167,Z1167⟩,⟨(R u121 Z2093 121),(R (R Z6543 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2839,(R Z7045 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z560,Z3858,(R (R Z7821 u44 44) u108 108),Z560⟩,⟨(R u91 Z1379 91),(R (R Z4962 u56 56) u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,Z6700,Z2332,Z2332⟩,⟨(R u121 Z2978 121),Z7173,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z710,Z4140,Z710,Z710⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5649 u56 56),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2464,(R (R Z6841 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3201,Z7287,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,Z7475,(R u1 Z100 1)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),Z4548,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,⟨(R u36 Z1830 36),(R (R Z6142 u44 44) u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2696 u100 100),Z6977,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z406,Z3690,Z7763,Z406⟩,⟨Z1194,(R Z4797 u8 8),Z1194,Z1194⟩,⟨Z2148,(R (R Z6573 u44 44) u108 108),Z2148,Z2148⟩,⟨Z2892,Z7076,Z2892,Z2892⟩⟩,⟨⟨Z608,Z3881,Z7837,Z608⟩,⟨(R u27 Z1396 27),Z5139,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,Z6732,Z2368,Z2368⟩,⟨Z3074,Z7196,Z3074,Z3074⟩⟩,⟨⟨Z735,Z4224,Z735,Z735⟩,⟨(R u91 Z1586 91),(R Z5849 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2552,(R Z6858 u104 104),Z2552,Z2552⟩,⟨Z3247,Z7356,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z173,Z3475,(R (R Z7653 u44 44) u108 108),Z173⟩,⟨(R Z1010 u18 18),Z4644,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1896 101),Z6257,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7004,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z480,Z3749,Z7782,Z480⟩,⟨Z1237,(R Z4847 u8 8),Z1237,Z1237⟩,⟨(R Z2195 u44 44),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2928 57),Z7133,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z650,(R Z4016 u8 8),Z650,Z650⟩,⟨(R u91 Z1428 91),(R Z5309 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2394,Z6758,Z2394,Z2394⟩,⟨(R u57 Z3117 57),Z7252,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z770,(R Z4300 u56 56),Z770,Z770⟩,⟨(R u94 Z1634 94),Z5962,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u82 Z2580 82),Z6875,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3276,(R Z7375 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z3572,Z7675,(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨Z1032,Z4700,Z1032,Z1032⟩,⟨(R u37 Z1962 37),(R (R Z6324 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2800,(R (R Z7021 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R Z509 u66 66),Z3810,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z509 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4885 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z6640 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2945 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z686,(R Z4064 u86 86),Z686,Z686⟩,⟨(R u85 Z1488 85),(R (R Z5477 u56 56) u86 86),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2432,Z6781,Z2432,Z2432⟩,⟨(R Z3181 u30 30),(R Z7269 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z796,Z4396,Z796,Z796⟩,⟨Z1657,(R (R Z6002 u44 44) u108 108),Z1657,Z1657⟩,⟨Z2626,Z6902,Z2626,Z2626⟩,⟨Z3304,Z7395,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u65 Z27 65)⟩,⟨Z820,Z4492,Z820,Z820⟩,⟨Z1811,Z6088,Z1811,Z1811⟩,⟨(R u36 Z2667 36),Z6931,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z384,Z3635,(R (R Z7748 u44 44) u108 108),Z384⟩,⟨(R u85 Z1177 85),(R (R Z4764 u8 8) u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2106 121),Z6550,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,Z7056,Z2845,Z2845⟩⟩,⟨⟨Z577,Z3862,(R (R Z7825 u44 44) u108 108),Z577⟩,⟨(R u91 Z1383 91),(R Z5052 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨(R u121 Z2982 121),(R Z7180 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 Z714 94),Z4160,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u27 Z1558 27),Z5736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6846,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3205,(R (R Z7300 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3441,Z7479,(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z4596,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u36 Z1842 36) u44 44),Z6196,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2700,Z6992,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3708,(R Z7770 u104 104),(R u65 Z434 65)⟩,⟨Z1203,(R (R Z4806 u8 8) u86 86),Z1203,Z1203⟩,⟨Z2161,Z6578,Z2161,Z2161⟩,⟨Z2903,Z7109,Z2903,Z2903⟩⟩,⟨⟨(R Z615 u108 108),Z3886,Z7846,(R Z615 u108 108)⟩,⟨(R u27 Z1400 27),Z5173,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,Z6742,Z2376,Z2376⟩,⟨Z3089,Z7228,Z3089,Z3089⟩⟩,⟨⟨Z751,Z4244,Z751,Z751⟩,⟨(R u91 Z1596 91),(R Z5853 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2563 u18 18),(R Z6862 u104 104),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3258,Z7360,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3515,(R Z7661 u104 104),(R (R Z189 u66 66) u100 100)⟩,⟨(R u82 Z1016 82),(R Z4657 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6265 u44 44) u108 108),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2758,Z7008,Z2758,Z2758⟩⟩,⟨⟨Z484,Z3757,Z7787,Z484⟩,⟨Z1247,(R Z4857 u8 8),Z1247,Z1247⟩,⟨Z2214,(R Z6608 u104 104),Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R Z7137 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4024 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,(R Z5404 u56 56),Z1447,Z1447⟩,⟨Z2404,Z6762,Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z7256,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z774,(R Z4320 u86 86),Z774,Z774⟩,⟨Z1641,Z5972,Z1641,Z1641⟩,⟨Z2584,Z6879,Z2584,Z2584⟩,⟨Z3291,(R (R Z7379 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3578,Z7682,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1040,(R Z4716 u56 56),Z1040,Z1040⟩,⟨(R u37 Z1972 37),(R (R Z6467 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2804 u86 86),Z7025,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u27 Z518 27),Z3818,(R Z7806 u104 104),(R u27 Z518 27)⟩,⟨(R Z1330 u30 30),(R (R Z4890 u8 8) u56 56),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2299,(R (R Z6644 u44 44) u108 108),Z2299,Z2299⟩,⟨(R u57 Z2949 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z698,Z4088,Z698,Z698⟩,⟨(R u94 Z1530 94),(R Z5492 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2437,Z6787,Z2437,Z2437⟩,⟨Z3186,(R (R Z7273 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R Z802 u8 8),Z4412,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6006,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2636,(R Z6909 u104 104),Z2636,Z2636⟩,⟨Z3309,(R (R Z7427 u44 44) u108 108),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3386,(R Z7466 u104 104),(R u1 Z37 1)⟩,⟨Z825,Z4520,Z825,Z825⟩,⟨(R Z1815 u100 100),Z6129,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z6940,Z2678,Z2678⟩⟩,⟨⟨Z391,Z3652,(R (R Z7752 u44 44) u108 108),Z391⟩,⟨Z1183,(R Z4776 u8 8),Z1183,Z1183⟩,⟨Z2122,Z6558,Z2122,Z2122⟩,⟨Z2855,(R (R Z7061 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z589 u44 44),Z3868,(R (R Z7829 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u91 Z1388 91),(R Z5069 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R (R Z6724 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7184,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z719,(R Z4175 u56 56),Z719,Z719⟩,⟨(R u27 Z1565 27),(R Z5749 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6850,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3221,(R (R Z7336 u44 44) u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3449,Z7486,(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R Z6201 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),Z6996,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3718,(R Z7774 u104 104),(R u65 Z447 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4811 u8 8) u86 86),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2165 u108 108),Z6586,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2909 u104 104),Z7114,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z621,(R Z3984 u8 8),Z7850,Z621⟩,⟨(R u27 Z1404 27),(R Z5188 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,Z6746,Z2380,Z2380⟩,⟨(R Z3101 u108 108),Z7232,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z755,Z4264,Z755,Z755⟩,⟨Z1606,(R Z5863 u56 56),Z1606,Z1606⟩,⟨Z2568,(R (R Z6866 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3263,Z7364,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3550,(R (R Z7667 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1022,Z4668,Z1022,Z1022⟩,⟨(R u101 Z1939 101),Z6276,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7012 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z492,Z3775,Z7792,Z492⟩,⟨Z1252,(R Z4873 u8 8),Z1252,Z1252⟩,⟨(R Z2221 u108 108),(R Z6620 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),Z7142,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z672,(R (R Z4035 u8 8) u56 56),Z672,Z672⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5412 u56 56),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2415,Z6770,Z2415,Z2415⟩,⟨(R u121 Z3144 121),Z7261,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z778,(R (R Z4355 u56 56) u86 86),Z778,Z778⟩,⟨(R u94 Z1645 94),Z5993,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2588,Z6891,Z2588,Z2588⟩,⟨Z3295,Z7383,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3593,Z7736,(R Z324 u8 8)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z4732,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u101 Z1996 101),Z6534,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,Z7030,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z544 91),Z3825,(R Z7810 u104 104),(R u91 Z544 91)⟩,⟨(R u94 (R u82 Z1350 82) 94),(R (R Z4899 u8 8) u56 56),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨(R u101 Z2311 101),Z6654,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2953 57),Z7161,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z702,(R Z4107 u56 56),Z702,Z702⟩,⟨(R u94 Z1538 94),(R (R Z5505 u56 56) u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2444,Z6791,Z2444,Z2444⟩,⟨(R u94 Z3193 94),(R (R Z7277 u44 44) u108 108),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z808,Z4428,Z808,Z808⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6018,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,Z6915,Z2644,Z2644⟩,⟨Z3313,Z7432,Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z7448,(R u1 Z5 1)⟩,⟨Z813,(R Z4456 u56 56),Z813,Z813⟩,⟨(R (R Z1760 u66 66) u100 100),Z6066,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2651,Z6923,Z2651,Z2651⟩⟩,⟨⟨(R Z348 u69 69),Z3615,(R (R (R Z7741 u44 44) u104 104) u108 108),(R Z348 u69 69)⟩,⟨Z1155,(R Z4751 u8 8),Z1155,Z1155⟩,⟨(R u36 Z2016 36),(R Z6539 u104 104),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R Z2831 u56 56),Z7038,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3840,(R (R Z7818 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u27 Z1374 27),Z4914,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2322 101),Z6685,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2975 121),Z7168,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4124,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5568 u56 56),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2455,Z6827,Z2455,Z2455⟩,⟨Z3198,Z7282,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z88,Z3415,(R (R Z7471 u44 44) u108 108),Z88⟩,⟨(R u82 Z924 82),(R Z4539 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u36 Z1824 36),Z6136,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2688,Z6973,Z2688,Z2688⟩⟩,⟨⟨(R Z403 u104 104),Z3668,Z7757,(R Z403 u104 104)⟩,⟨(R u85 Z1189 85),(R Z4782 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2138 u44 44),(R Z6570 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2887,Z7072,Z2887,Z2887⟩⟩,⟨⟨Z602,Z3877,Z7834,Z602⟩,⟨(R u91 Z1393 91),(R (R Z5098 u56 56) u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2362,Z6729,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7193,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z731,Z4192,Z731,Z731⟩,⟨(R u91 Z1580 91),(R Z5843 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2537 u81 81),Z6855,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3241,Z7353,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3469,Z7648,(R u36 Z161 36)⟩,⟨Z989,Z4632,Z989,Z989⟩,⟨(R u101 Z1892 101),Z6220,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7001 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z472,Z3743,(R (R Z7779 u44 44) u108 108),Z472⟩,⟨Z1234,(R Z4843 u8 8),Z1234,Z1234⟩,⟨Z2170,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2923 57),(R (R Z7130 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z643,(R Z4004 u8 8),Z643,Z643⟩,⟨(R u91 Z1425 91),(R Z5264 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z6755,Z2388,Z2388⟩,⟨(R u57 Z3110 57),(R Z7249 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z765,Z4288,Z765,Z765⟩,⟨(R Z1628 u30 30),Z5954,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u82 Z2577 82),Z6871,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3270,(R Z7372 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3568,(R (R Z7672 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨(R u82 Z1029 82),Z4688,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1959 37),(R Z6318 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,(R (R Z7018 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z504,Z3786,(R (R (R Z7799 u44 44) u104 104) u108 108),Z504⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4882 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2284 37),(R (R Z6637 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),(R Z7150 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z680,Z4052,Z680,Z680⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5462 u86 86),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2429,Z6775,Z2429,Z2429⟩,⟨Z3172,(R Z7266 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z789,Z4372,Z789,Z789⟩,⟨Z1650,(R Z5999 u104 104),Z1650,Z1650⟩,⟨Z2618,Z6898,Z2618,Z2618⟩,⟨Z3300,Z7390,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R Z7453 u104 104),(R u1 Z11 1)⟩,⟨Z817,Z4472,Z817,Z817⟩,⟨Z1765,(R (R Z6074 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u36 Z2661 36),Z6927,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z380,Z3620,(R Z7745 u104 104),Z380⟩,⟨Z1173,(R Z4759 u8 8),Z1173,Z1173⟩,⟨(R u121 Z2096 121),(R (R Z6544 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2840,Z7049,Z2840,Z2840⟩⟩,⟨⟨Z565,Z3859,(R (R Z7822 u44 44) u108 108),Z565⟩,⟨(R u91 Z1380 91),(R Z4987 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,Z6713,Z2339,Z2339⟩,⟨(R u121 Z2979 121),Z7176,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u94 Z711 94),Z4144,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5689 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2465,Z6842,Z2465,Z2465⟩,⟨(R u94 Z3202 94),Z7290,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3433,Z7476,(R u1 Z101 1)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4552,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u36 Z1831 36),Z6156,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2697 u100 100),Z6979,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z411 1),Z3692,Z7764,(R u1 Z411 1)⟩,⟨Z1199,(R (R Z4801 u8 8) u86 86),Z1199,Z1199⟩,⟨Z2150,(R (R Z6574 u44 44) u108 108),Z2150,Z2150⟩,⟨Z2896,Z7079,Z2896,Z2896⟩⟩,⟨⟨Z612,Z3882,Z7838,Z612⟩,⟨(R u27 Z1397 27),(R Z5144 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2369,Z6736,Z2369,Z2369⟩,⟨(R Z3075 u44 44),Z7197,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z739,Z4228,Z739,Z739⟩,⟨(R u91 Z1590 91),Z5850,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2553,(R Z6859 u104 104),Z2553,Z2553⟩,⟨Z3251,Z7357,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z175,Z3508,Z7654,Z175⟩,⟨(R Z1011 u18 18),Z4648,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1898 101),Z6258,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7005,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z481,Z3750,Z7783,Z481⟩,⟨Z1244,(R Z4852 u8 8),Z1244,Z1244⟩,⟨Z2207,(R Z6605 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z7134,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z656,(R Z4020 u8 8),Z656,Z656⟩,⟨(R u91 Z1429 91),(R (R Z5323 u56 56) u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2398,Z6759,Z2398,Z2398⟩,⟨(R u57 Z3118 57),Z7253,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z771,Z4304,Z771,Z771⟩,⟨(R u94 Z1635 94),Z5963,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2581,Z6876,Z2581,Z2581⟩,⟨Z3277,(R Z7376 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3574,Z7676,(R (R Z295 u66 66) u69 69)⟩,⟨Z1033,Z4704,Z1033,Z1033⟩,⟨(R u37 Z1969 37),Z6456,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2801 u86 86),Z7022,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z510 u66 66),Z3811,(R Z7803 u104 104),(R Z510 u66 66)⟩,⟨Z1307,(R Z4886 u8 8),Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R (R Z6641 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,(R (R Z7154 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z689,Z4068,Z689,Z689⟩,⟨(R u85 Z1493 85),(R Z5479 u86 86),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2433,Z6783,Z2433,Z2433⟩,⟨(R Z3182 u30 30),(R Z7270 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R Z798 u8 8),Z4400,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1659,(R (R Z6003 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2627,Z6905,Z2627,Z2627⟩,⟨Z3305,Z7424,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7462 u104 104),(R u65 Z32 65)⟩,⟨Z821,(R Z4500 u56 56),Z821,Z821⟩,⟨(R Z1812 u100 100),Z6096,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2674,Z6934,Z2674,Z2674⟩⟩,⟨⟨Z385,Z3637,(R (R Z7749 u44 44) u108 108),Z385⟩,⟨(R u85 Z1178 85),(R Z4765 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2109 121),Z6552,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2850,Z7058,Z2850,Z2850⟩⟩,⟨⟨Z579,Z3863,(R (R Z7826 u44 44) u108 108),Z579⟩,⟨(R u91 Z1384 91),(R Z5053 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z6721,Z2348,Z2348⟩,⟨Z2998,(R (R Z7181 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z715,Z4164,Z715,Z715⟩,⟨(R u27 Z1559 27),Z5737,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6847,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3211,Z7301,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3443,Z7480,(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z4600,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z6197,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),(R Z6993 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3710,(R Z7771 u104 104),(R u65 Z437 65)⟩,⟨Z1206,(R (R Z4807 u8 8) u86 86),Z1206,Z1206⟩,⟨Z2162,Z6580,Z2162,Z2162⟩,⟨(R Z2906 u104 104),(R Z7110 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z616 u108 108),Z3946,Z7847,(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),(R Z5174 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,Z6743,Z2377,Z2377⟩,⟨Z3096,Z7229,Z3096,Z3096⟩⟩,⟨⟨Z752,Z4248,Z752,Z752⟩,⟨(R u91 Z1597 91),Z5854,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2564 u18 18),(R (R Z6863 u44 44) u108 108),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3259,Z7361,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3539,(R Z7662 u104 104),(R (R Z190 u66 66) u100 100)⟩,⟨(R u82 Z1018 82),(R Z4659 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1936 101),(R (R Z6266 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2760,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2760,Z2760⟩⟩,⟨⟨Z485,Z3758,Z7789,Z485⟩,⟨(R Z1248 u86 86),(R Z4858 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R Z2217 u108 108),(R Z6610 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4028 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5405,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2406,Z6764,Z2406,Z2406⟩,⟨(R u121 Z3138 121),(R Z7257 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z775,(R Z4328 u86 86),Z775,Z775⟩,⟨Z1642,Z5989,Z1642,Z1642⟩,⟨(R u82 Z2585 82),Z6880,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3292,(R (R Z7380 u44 44) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z300,Z3579,(R Z7733 u104 104),Z300⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R Z4720 u56 56),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z1973 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2805 u86 86),Z7026,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u27 Z522 27),Z3820,(R Z7807 u104 104),(R u27 Z522 27)⟩,⟨(R u94 (R u82 Z1344 82) 94),(R Z4891 u8 8),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R u101 Z2304 101),(R (R Z6646 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2950 57),Z7158,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z699,Z4096,Z699,Z699⟩,⟨(R u94 Z1532 94),(R (R Z5499 u56 56) u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2438,Z6788,Z2438,Z2438⟩,⟨Z3187,(R (R Z7274 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R Z803 u8 8),Z4416,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6012,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2639,(R (R Z6910 u44 44) u108 108),Z2639,Z2639⟩,⟨Z3310,Z7428,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3388,(R Z7467 u104 104),(R u1 Z39 1)⟩,⟨Z826,Z4524,Z826,Z826⟩,⟨Z1817,Z6130,Z1817,Z1817⟩,⟨Z2680,Z6941,Z2680,Z2680⟩⟩,⟨⟨Z393,Z3658,(R (R Z7753 u44 44) u108 108),Z393⟩,⟨Z1184,(R Z4777 u8 8),Z1184,Z1184⟩,⟨Z2124,Z6562,Z2124,Z2124⟩,⟨Z2856,Z7062,Z2856,Z2856⟩⟩,⟨⟨(R Z590 u44 44),Z3873,(R (R Z7830 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u91 Z1389 91),Z5079,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),Z6725,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7186,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z724,(R Z4176 u56 56),Z724,Z724⟩,⟨(R u27 Z1566 27),(R Z5798 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z6851,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3233,Z7338,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,(R Z7644 u104 104),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z4616,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6203 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2714 37),Z6997,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3719,(R Z7775 u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4812 u8 8) u86 86),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2166 u108 108),Z6587,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2910 u104 104),Z7115,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z634,(R Z3988 u8 8),Z634,Z634⟩,⟨(R u91 Z1421 91),(R Z5189 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,Z6748,Z2381,Z2381⟩,⟨(R Z3102 u108 108),Z7233,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z757,Z4268,Z757,Z757⟩,⟨Z1615,(R Z5869 u56 56),Z1615,Z1615⟩,⟨Z2570,(R (R Z6867 u44 44) u108 108),Z2570,Z2570⟩,⟨Z3264,Z7365,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3551,(R (R Z7668 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1025,Z4672,Z1025,Z1025⟩,⟨(R u101 Z1940 101),Z6288,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7014 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z495,Z3776,Z7794,Z495⟩,⟨(R Z1253 u86 86),(R Z4874 u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2222,(R (R Z6629 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z7143,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R (R Z4036 u8 8) u56 56),Z673,Z673⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z5427 u56 56) u86 86),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2418,(R Z6771 u104 104),Z2418,Z2418⟩,⟨(R u121 Z3150 121),Z7262,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z780,(R (R Z4356 u56 56) u86 86),Z780,Z780⟩,⟨(R u94 Z1646 94),Z5994,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2594,Z6892,Z2594,Z2594⟩,⟨Z3296,Z7385,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z332,Z3595,Z7737,Z332⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z4736 u8 8) u86 86),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 Z1997 101),Z6535,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2827 u56 56),Z7031,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3830,(R Z7811 u104 104),(R u91 Z546 91)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R Z4900 u8 8) u56 56),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨(R u101 Z2313 101),Z6660,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2955 57),Z7163,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4108 u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1539 94),(R Z5506 u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2445,(R Z6821 u104 104),Z2445,Z2445⟩,⟨(R u94 Z3194 94),Z7278,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z809,Z4436,Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6022,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,Z6916,Z2646,Z2646⟩,⟨Z3314,Z7444,Z3314,Z3314⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,Z7449,(R u1 Z7 1)⟩,⟨Z814,Z4460,Z814,Z814⟩,⟨(R (R Z1761 u66 66) u100 100),Z6067,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u36 Z2655 36),(R Z6924 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z349 u69 69),Z3616,(R Z7742 u104 104),(R Z349 u69 69)⟩,⟨Z1157,(R Z4752 u8 8),Z1157,Z1157⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6541 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2834,Z7043,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z557 91),Z3841,(R (R Z7819 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),(R Z4933 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,Z6687,Z2325,Z2325⟩,⟨(R u121 Z2976 121),Z7169,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z708,Z4128,Z708,Z708⟩,⟨(R u94 Z1549 94),Z5602,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2458 u44 44),Z6839,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u94 Z3199 94),Z7284,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R (R Z7472 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R Z4540 u56 56),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,⟨(R u36 Z1825 36),(R Z6138 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2691,(R (R Z6975 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R Z404 u104 104),Z3670,Z7761,(R Z404 u104 104)⟩,⟨(R u85 Z1190 85),(R Z4783 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2140 u44 44),(R Z6571 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2889,(R Z7074 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z603,Z3879,Z7835,Z603⟩,⟨Z1394,(R Z5100 u86 86),Z1394,Z1394⟩,⟨Z2366,Z6730,Z2366,Z2366⟩,⟨Z3052,(R Z7194 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z732,Z4212,Z732,Z732⟩,⟨(R u91 Z1584 91),(R Z5847 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2541,Z2541⟩,⟨Z3245,(R Z7354 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3470,Z7650,(R Z162 u8 8)⟩,⟨Z995,(R Z4636 u56 56),Z995,Z995⟩,⟨(R u101 Z1894 101),Z6254,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2738 101),(R (R Z7002 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z475,Z3745,(R (R Z7780 u44 44) u108 108),Z475⟩,⟨Z1235,(R (R Z4845 u8 8) u56 56),Z1235,Z1235⟩,⟨(R Z2193 u44 44),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2924 57),Z7131,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z644,(R Z4007 u8 8),Z644,Z644⟩,⟨(R u91 Z1426 91),(R Z5294 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R Z6756 u104 104),Z2389,Z2389⟩,⟨(R u57 Z3111 57),(R (R Z7250 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z766,Z4292,Z766,Z766⟩,⟨(R Z1629 u30 30),Z5960,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2578,Z6872,Z2578,Z2578⟩,⟨Z3271,(R Z7373 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3569,Z7673,(R (R Z271 u8 8) u38 38)⟩,⟨(R u82 Z1030 82),Z4692,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1960 37),(R Z6320 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,(R (R Z7019 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨(R Z506 u66 66),Z3789,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z506 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4883 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),(R (R Z6638 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),(R Z7151 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z682,Z4056,Z682,Z682⟩,⟨(R u94 Z1483 94),(R Z5463 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2430,Z6776,Z2430,Z2430⟩,⟨Z3175,(R Z7267 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z790,Z4380,Z790,Z790⟩,⟨Z1651,(R Z6000 u104 104),Z1651,Z1651⟩,⟨Z2621,Z6899,Z2621,Z2621⟩,⟨Z3302,Z7393,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R (R Z7454 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z818,Z4480,Z818,Z818⟩,⟨(R u36 Z1773 36),(R (R Z6076 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2662,Z6928,Z2662,Z2662⟩⟩,⟨⟨Z381,Z3632,(R Z7746 u104 104),Z381⟩,⟨(R u85 Z1175 85),(R Z4761 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2100 121),Z6546,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2841,Z7050,Z2841,Z2841⟩⟩,⟨⟨Z566,Z3860,(R (R Z7823 u44 44) u108 108),Z566⟩,⟨(R u91 Z1381 91),(R Z5008 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z6715,Z2341,Z2341⟩,⟨(R u121 Z2980 121),Z7178,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z712,Z4148,Z712,Z712⟩,⟨Z1553,(R Z5734 u56 56),Z1553,Z1553⟩,⟨Z2471,Z6843,Z2471,Z2471⟩,⟨(R u94 Z3203 94),Z7297,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,Z7477,(R u65 Z115 65)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),Z4592,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,⟨(R u36 Z1834 36),Z6176,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2698 u100 100),Z6980,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3694,Z7765,(R u1 Z415 1)⟩,⟨Z1201,(R (R Z4804 u8 8) u86 86),Z1201,Z1201⟩,⟨Z2152,(R (R Z6575 u44 44) u108 108),Z2152,Z2152⟩,⟨Z2898,Z7080,Z2898,Z2898⟩⟩,⟨⟨(R Z613 u108 108),Z3883,Z7840,(R Z613 u108 108)⟩,⟨(R u27 Z1398 27),(R Z5161 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6738,Z2371,Z2371⟩,⟨(R Z3076 u44 44),Z7199,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z747,Z4232,Z747,Z747⟩,⟨(R u91 Z1591 91),Z5851,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,(R Z6860 u104 104),Z2558,Z2558⟩,⟨Z3253,Z7358,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z184,Z3509,Z7658,Z184⟩,⟨(R Z1013 u18 18),Z4652,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1899 101),(R Z6262 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7006,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z482,Z3754,Z7785,Z482⟩,⟨Z1245,(R (R Z4855 u8 8) u56 56),Z1245,Z1245⟩,⟨Z2209,(R Z6606 u104 104),Z2209,Z2209⟩,⟨(R u121 Z2930 121),Z7135,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4021 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),(R Z5399 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z7254,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z772,Z4308,Z772,Z772⟩,⟨(R u94 Z1636 94),Z5969,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u82 Z2582 82),Z6877,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3280,(R (R Z7377 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3575,Z7678,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z1034,Z4708,Z1034,Z1034⟩,⟨(R u37 Z1970 37),(R (R Z6465 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2802 u86 86),Z7023,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z511 u66 66),Z3816,(R Z7804 u104 104),(R Z511 u66 66)⟩,⟨(R (R Z1328 u18 18) u30 30),(R Z4887 u8 8),(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨(R u37 Z2294 37),(R (R Z6642 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2947 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z694 u30 30),Z4072,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1527 94),(R (R Z5484 u56 56) u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2434,(R Z6785 u104 104),Z2434,Z2434⟩,⟨(R Z3183 u30 30),(R Z7271 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z799 u8 8),Z4404,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6004 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2630,Z6907,Z2630,Z2630⟩,⟨Z3307,Z7425,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3382,(R Z7463 u104 104),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z822,Z4504,Z822,Z822⟩,⟨(R Z1813 u100 100),Z6108,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2675,Z6936,Z2675,Z2675⟩⟩,⟨⟨Z387,Z3641,(R (R Z7750 u44 44) u108 108),Z387⟩,⟨Z1181,(R Z4766 u8 8),Z1181,Z1181⟩,⟨Z2112,Z6554,Z2112,Z2112⟩,⟨Z2853,Z7059,Z2853,Z2853⟩⟩,⟨⟨Z586,Z3864,(R (R Z7827 u44 44) u108 108),Z586⟩,⟨(R u91 Z1385 91),Z5064,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),Z6722,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7182,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4168,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u27 Z1560 27),(R Z5747 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2485 u104 104),(R Z6848 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3219,Z7333,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,Z7481,(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z4604,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z6199,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2706 37),(R (R Z6994 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3713,(R Z7772 u104 104),(R u65 Z441 65)⟩,⟨Z1212,(R (R (R Z4809 u8 8) u56 56) u86 86),Z1212,Z1212⟩,⟨Z2163,Z6582,Z2163,Z2163⟩,⟨Z2907,(R (R Z7111 u44 44) u108 108),Z2907,Z2907⟩⟩,⟨⟨(R Z617 u108 108),(R Z3976 u8 8),Z7848,(R Z617 u108 108)⟩,⟨(R u27 Z1402 27),Z5177,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,Z6744,Z2378,Z2378⟩,⟨(R Z3099 u108 108),(R Z7230 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z753,Z4252,Z753,Z753⟩,⟨(R u91 Z1598 91),(R Z5857 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2565 u18 18),(R (R Z6864 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3260,(R Z7362 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3545,(R Z7663 u104 104),(R (R Z191 u66 66) u100 100)⟩,⟨(R u82 Z1019 82),(R Z4660 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1937 101),(R (R Z6268 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2762,(R Z7010 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z488,Z3762,Z7790,Z488⟩,⟨(R Z1249 u86 86),(R Z4869 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R Z2219 u108 108),(R Z6612 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z7139,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4032 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5408 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2407,Z6767,Z2407,Z2407⟩,⟨(R u121 Z3142 121),(R (R Z7258 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z776,(R Z4336 u86 86),Z776,Z776⟩,⟨(R u94 Z1643 94),Z5990,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u82 Z2586 82),Z6882,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3293,(R (R Z7381 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3589,(R (R Z7734 u44 44) u108 108),(R Z322 u8 8)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z4724,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z1974 37),Z6480,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2806,Z7028,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),Z3823,(R Z7808 u104 104),(R u27 Z531 27)⟩,⟨(R u82 Z1347 82),(R Z4892 u8 8),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2307 101),(R (R Z6650 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),Z7159,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 Z700 94),Z4100,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1533 94),(R (R Z5503 u56 56) u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2439,Z6789,Z2439,Z2439⟩,⟨(R u94 Z3188 94),(R (R Z7275 u44 44) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z805,Z4420,Z805,Z805⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6014,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2641,Z6911,Z2641,Z2641⟩,⟨Z3311,Z7429,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3390,(R (R Z7468 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z827,Z4528,Z827,Z827⟩,⟨(R u36 Z1819 36),Z6131,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2682,Z6943,Z2682,Z2682⟩⟩,⟨⟨Z396,Z3661,Z7754,Z396⟩,⟨(R u85 Z1186 85),(R Z4778 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2134,Z6564,Z2134,Z2134⟩,⟨Z2857,Z7064,Z2857,Z2857⟩⟩,⟨⟨Z592,Z3874,(R (R Z7831 u44 44) u108 108),Z592⟩,⟨(R u91 Z1390 91),(R Z5084 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z6726,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7187,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z726,Z4180,Z726,Z726⟩,⟨(R u27 Z1570 27),(R Z5812 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z6852,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3234,Z7339,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R (R Z7645 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z4620,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z6998,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z455,Z3722,(R (R Z7776 u44 44) u108 108),Z455⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4834 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2167 u108 108),Z6588,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z2911 u104 104),Z7116,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z639,(R (R Z3992 u8 8) u86 86),Z639,Z639⟩,⟨(R u91 Z1422 91),Z5191,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z6749,Z2382,Z2382⟩,⟨(R Z3103 u108 108),Z7235,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z758,Z4272,Z758,Z758⟩,⟨Z1625,(R Z5870 u56 56),Z1625,Z1625⟩,⟨(R u82 Z2571 82),(R (R Z6868 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3265,Z7366,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3563,(R (R Z7669 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1026 82),Z4676,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1941 101),Z6310,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7015 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z497,Z3780,Z7795,Z497⟩,⟨Z1254,(R Z4875 u8 8),Z1254,Z1254⟩,⟨Z2276,(R (R Z6630 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z2938 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z675,(R Z4040 u8 8),Z675,Z675⟩,⟨(R u94 Z1476 94),(R (R Z5439 u56 56) u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2420,(R (R Z6772 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3155,Z7263,Z3155,Z3155⟩⟩,⟨⟨Z783,(R Z4360 u86 86),Z783,Z783⟩,⟨(R u94 Z1647 94),Z5995,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2595,(R Z6893 u104 104),Z2595,Z2595⟩,⟨Z3297,Z7386,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z334,Z3596,Z7738,Z334⟩,⟨Z1111,(R Z4742 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1998 101),Z6536,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2828 u56 56),Z7032,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3833,(R Z7812 u104 104),(R u91 Z548 91)⟩,⟨(R u94 Z1352 94),(R Z4901 u8 8),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u101 Z2316 101),Z6664,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2956 57),Z7165,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z704,Z4112,Z704,Z704⟩,⟨(R u94 Z1542 94),(R Z5507 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2449,(R (R Z6822 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3195,Z7279,Z3195,Z3195⟩⟩,⟨⟨Z810,Z4444,Z810,Z810⟩,⟨Z1712,Z6024,Z1712,Z1712⟩,⟨Z2647,Z6917,Z2647,Z2647⟩,⟨Z3315,(R Z7445 u104 104),Z3315,Z3315⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40931 ok40931)
