import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s26450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (node (lf 4094042157) (lf 7822176177757792567324) (lf 4094042157) (lf 4094042157)) (node (lf 1695883) (lf 8191246158425383026700) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167084) (lf 8117504250012521594950) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103366442524820) (lf 8412616112101741101100) (lf 103366442524820) (lf 103366442524820)) (node (lf 14295802005) (lf 8191345238716696985614) (lf 14295802005) (lf 14295802005)) (lf 8389615675)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 106115557187765) (lf 9298240000213807661152) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890977949) (lf 114359544709146) (lf 123709890977949) (lf 123709890977949)) (lf 70926889590849)) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 8707854069482969071624) (lf 1614019) (lf 1614019)) (node (lf 8634112179769926238370) (lf 1622086) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326235))) (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 129754184654988) (lf 7822320292945868685340) (lf 129754184654988) (lf 129754184654988)) (node (lf 8707854109071898083468) (lf 9445795892225754628108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419347153) (lf 9445723872015111913552) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 7084387492795500675124) (lf 4362543157) (lf 4362543157)) (node (lf 14430150857) (lf 9445426601454356086804) (lf 14430150857) (lf 14430150857)) (lf 68727329366109)) (node (node (lf 12416393353) (lf 1117002671837872200) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697948) (lf 8707493781512778776584) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 52232909938719) (lf 7305793443383040573466) (lf 52232909938719) (lf 52232909938719)) (lf 141304224751857)) (node (node (lf 10671595673) (lf 105564659515436) (lf 10671595673) (lf 10671595673)) (node (lf 8412670172895966150788) (lf 6493920523659648335884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008761233574) (lf 2097280) (lf 127008761233574) (lf 127008761233574)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 104465350049934) (lf 8855211866882985787432) (lf 104465350049934) (lf 104465350049934)) (node (lf 62128917192777) (lf 8117261024846317568014) (lf 62128917192777) (lf 62128917192777)) (lf 2056419)) (node (node (lf 10403111059) (lf 954870334661230632) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 8855464078357723643962) (lf 16711622809) (lf 16711622809)) (node (lf 16711950489) (lf 7231970434992514236436) (lf 16711950489) (lf 16711950489)) (lf 139104664527069)) (node (node (lf 1286173) (lf 1144031966183538774) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 8191047997842755108872) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329693) (lf 122056126218266) (lf 70925010329693) (lf 70925010329693)) (lf 3318163)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8707556834106585333772) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121000009) (lf 8707854091473201627184) (lf 8121000009) (lf 8121000009)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 9298275998224501112872) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 7231970431693979353102) (lf 14698586323) (lf 14698586323)) (lf 16712114389)) (node (node (lf 117110136348821) (lf 1026927929101942830) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064504365) (lf 9372081002112122585152) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853147) (lf 8707800032884510294036) (lf 14832853147) (lf 14832853147)) (lf 1153061709118423230)) (node (node (lf 86322065875085) (lf 1117024662070427760) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575601) (lf 8191147077034557440008) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 120958896275516) (lf 15101305041) (lf 15101305041)) (lf 3162383)) (node (node (lf 101716705222793) (lf 139654083887216) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399305) (lf 8117360102938608271372) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930661) (lf 108864805060676) (lf 68727060930661) (lf 68727060930661)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 7315365933) (lf 6862963500321660567580) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 8117504218126684389388) (lf 1794187) (lf 1794187)) (node (lf 9298240007367613317292) (lf 9445669823322025230406) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171595) (lf 1026927927625547800) (lf 1171595) (lf 1171595)) (node (lf 134153036538004) (lf 8265096202707324796972) (lf 134153036538004) (lf 134153036538004)) (node (lf 9003002017000365523092) (lf 122055320911886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599003)) (node (node (lf 1261038683667218452) (lf 1116999922857476160) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021021) (lf 9150621013826612281444) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 1261594) (lf 139103053717661) (lf 139103053717661)) (lf 70926621089889)) (node (node (lf 10551960982613777399830) (lf 95668786282536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 9445795890026731372552) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 129756331606096) (lf 130307497681093) (lf 130307497681093)) (lf 3195179))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 6493920524759159963662) (lf 5436465167) (lf 5436465167)) (node (lf 140753663525072) (lf 129757136912476) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 9961593105864873598982) (lf 1144021518205829148) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543129) (lf 8486340042399976734772) (lf 4362543129) (lf 4362543129)) (node (lf 16711950551) (lf 108861583835156) (lf 16711950551) (lf 16711950551)) (lf 141304224768237)) (node (node (lf 50031738724379) (lf 1008922877850550356) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 78074452492296) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 9445615755937240875034) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224686273)) (node (node (lf 15101075615) (lf 131952938975276) (lf 15101075615) (lf 15101075615)) (node (lf 98531217785703672605851654) (lf 7674512144379207122956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016421) (lf 8191237171017337569328) (lf 8121016421) (lf 8121016421)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688745) (lf 8855337967672552390696) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756686) (lf 96766553096206) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007157)) (node (node (lf 29139004497941) (lf 1135014319756378152) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 9298059838636526469184) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117010369560772760) (lf 8117450179329202356244) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445872513900345131196)) (node (node (lf 33537051025421) (lf 1080987068958376032) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088922204) (lf 103365904662576) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3547567)) (node (node (lf 11342766243) (lf 139650862661696) (lf 11342766243) (lf 11342766243)) (node (lf 4899512329) (lf 103363488743436) (lf 4899512329) (lf 4899512329)) (node (lf 8121098281) (lf 129754184122416) (lf 8121098281) (lf 8121098281)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 16107266160) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607913) (lf 8855220876281263800364) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 7674728318260832927758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549813)) (node (node (lf 7822230218758660702340) (lf 1008913530995081268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860077) (lf 8855446071655795523656) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 8707854076080038838292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023841401)) (node (node (lf 121506572230797) (lf 1144050657881211000) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559217) (lf 7305793433487435923464) (lf 12953559217) (lf 12953559217)) (node (lf 15101305041) (lf 140750105870396) (lf 15101305041) (lf 15101305041)) (lf 3277077)) (node (node (lf 828759099802173576) (lf 8855139800492854706200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745539) (lf 7231970430594467725324) (lf 745539) (lf 745539)) (node (lf 13429734148749317144620) (lf 8707800059272789360708) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3178861) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 9150359765465805717532) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906513101) (lf 9445669791436188024844) (lf 15906513101) (lf 15906513101)) (node (lf 7584194609) (lf 8707863110767084290118) (lf 7584194609) (lf 7584194609))) (node (node (lf 147337511018500) (lf 1135014318682636312) (lf 147337511018500) (lf 147337511018500)) (node (lf 1396149973103722518) (lf 8855446056262632734764) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1540282755446259734) (lf 6493947549655459119124) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 17114816699)) (node (node (lf 84122774184073) (lf 963880284506996808) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557073053) (lf 9150666050922397696102) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298167940976811278492) (lf 7674638252865355120666) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 116061638510497148122693696)) (node (node (lf 14966579355) (lf 125355600674856) (lf 14966579355) (lf 14966579355)) (node (lf 11953940559313576148996) (lf 7231763265011608305676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129757741859012) (lf 129757136912476) (lf 129757741859012) (lf 129757741859012)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 34637904994319) (lf 9150593952646429409308) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448519) (lf 8117234003248553295886) (lf 14027448519) (lf 14027448519)) (node (lf 140753663295664) (lf 140753327095916) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927837190347636870) (lf 954870333990141982) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12953526453) (lf 8486367063997741006900) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 129752305074196) (lf 15101239497) (lf 15101239497)) (lf 139105067180221)) (node (node (lf 10404369013426366930962) (lf 1117009268907638868) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341791) (lf 81372987424776) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 8707755000186771390490) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482770506747171700960)) (node (node (lf 15101075609) (lf 131953073193006) (lf 15101075609) (lf 15101075609)) (node (lf 8486430125394151096454) (lf 9445399575458545303564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584145481) (lf 8117459201921619902512) (lf 7584145481) (lf 7584145481)) (lf 3375425))) (node (node (node (lf 882786900221427845) (lf 13087653934) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11216124826914795126824) (lf 9298113868637915480104) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1008921229322191048) (lf 114358739402766) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389566565)) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261210) (lf 8855464081656258527296) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376104027) (lf 9445615752638705991700) (lf 6376104027) (lf 6376104027)) (lf 9445872510601273245884)) (node (node (lf 51129237020685) (lf 1035953271707844708) (lf 51129237020685) (lf 51129237020685)) (node (lf 70922862567473) (lf 122054918258696) (lf 70922862567473) (lf 70922862567473)) (node (lf 123710025212113) (lf 120958090969136) (lf 123710025212113) (lf 123710025212113)) (lf 3227913)) (node (node (lf 15503515811) (lf 131955623329876) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 120955675049996) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 107764756545596) (lf 1007723) (lf 1007723)) (lf 3490121))) (node (node (node (lf 9740061028098481635332) (lf 16913031292) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564880044) (lf 8264952087519248678956) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832804051) (lf 7674737325460087685134) (lf 14832804051) (lf 14832804051)) (lf 2039929)) (node (node (lf 5838675991) (lf 1135014320561684532) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 9150611991234194735176) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057749) (lf 122055723565076) (lf 68725987057749) (lf 68725987057749)) (lf 70927023808625)) (node (node (lf 14832345237) (lf 94568469331996) (lf 14832345237) (lf 14832345237)) (node (lf 17248559289) (lf 107761266884616) (lf 17248559289) (lf 17248559289)) (node (lf 2105569) (lf 122058944790596) (lf 2105569) (lf 2105569)) (lf 3473689)) (node (node (lf 7181131821) (lf 6862999526919656341528) (lf 7181131821) (lf 7181131821)) (node (lf 1695949) (lf 7305793435686459179020) (lf 1695949) (lf 1695949)) (node (lf 132507057873125) (lf 8707854102468317904964) (lf 132507057873125) (lf 132507057873125)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 8265006121918684200988) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 9445723834631716569100) (lf 13758931085) (lf 13758931085)) (node (lf 8657969233) (lf 140750776959046) (lf 8657969233) (lf 8657969233))) (node (node (lf 918820095354028164) (lf 878300893853155356) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564839) (lf 8855473077860397006892) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 7674539170375017906196) (lf 14967038103) (lf 14967038103)) (lf 68727732019293)) (node (node (lf 12416393365) (lf 1080973871060746312) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971885) (lf 9372081032898448162936) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034719) (lf 7231970438291049119770) (lf 53332690034719) (lf 53332690034719)) (lf 141304358969585)) (node (node (lf 14966579343) (lf 138549740404776) (lf 14966579343) (lf 14966579343)) (node (lf 8412670172896167502018) (lf 8190993956846249820172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024071) (lf 1818718) (lf 6913024071) (lf 6913024071)) (lf 3424565))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 104465417232550) (lf 9372026939125384740892) (lf 104465417232550) (lf 104465417232550)) (node (lf 13893165199) (lf 84671925010446) (lf 13893165199) (lf 13893165199)) (lf 1666398940121808978)) (node (node (lf 1812111379) (lf 1116999920575774750) (lf 1812111379) (lf 1812111379)) (node (lf 12953526441) (lf 8265006138411358617658) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 7305703368091958116372) (lf 14295834777) (lf 14295834777)) (lf 141304224719037)) (node (node (lf 8043492070650799079562) (lf 1026938375871692886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341855) (lf 81372987424776) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918370892693662) (lf 114359544709146) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770504547611443392)) (node (node (lf 123158188507292) (lf 138550545711156) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120453701) (lf 7305604284502109274124) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912811049) (lf 8117504237917893689392) (lf 6912811049) (lf 6912811049)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 13423370312) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783085) (lf 9371954888128416448552) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653896) (lf 1163278) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7852564533)) (node (node (lf 99516339658901) (lf 1116999921515298860) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738222026805) (lf 9298239982621621616704) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255135771) (lf 8707754996888236507156) (lf 8255135771) (lf 8255135771)) (lf 141304358985951)) (node (node (lf 10537361557) (lf 1144039662764933220) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705601584) (lf 7231916385199915925512) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 17248821471) (lf 140749300564016) (lf 17248821471) (lf 17248821471)) (lf 3244301)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 140746884644876) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 120958896275516) (lf 1941613) (lf 1941613)) (lf 3260747))) (node (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136852) (lf 9297996777246626889772) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14832804037) (lf 8117504219226196017166) (lf 14832804037) (lf 14832804037)) (lf 140754200461496)) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 9372026963314640552008) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492374438441861204) (lf 96767358402586) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023743041)) (node (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 9445624753240890982408) (lf 565315) (lf 565315)) (node (lf 15369789603) (lf 114362497499206) (lf 15369789603) (lf 15369789603)) (lf 3195163)) (node (node (lf 1342130966160048162) (lf 6346391615862070296604) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1679499) (lf 107761535320076) (lf 1679499) (lf 1679499)) (node (lf 132507057823917) (lf 122058944790596) (lf 132507057823917) (lf 132507057823917)) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 3288702989) (lf 8264898035527627112476) (lf 3288702989) (lf 3288702989)) (node (lf 1794243) (lf 8707754992490189996044) (lf 1794243) (lf 1794243)) (node (lf 8855504637150434525356) (lf 8191291226307494019142) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 900812294652502150) (lf 900827138058944536) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134153036562613) (lf 8486403088396713525292) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443416725) (lf 8707854072781503954958) (lf 16443416725) (lf 16443416725)) (lf 8523833403)) (node (node (lf 13745439023113) (lf 1026927930309902400) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557187757) (lf 9372026976508780085344) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053766813) (lf 120956614574106) (lf 139103053766813) (lf 139103053766813)) (lf 70926889525345)) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 120955406614536) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 140750776959046) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 1062952877965025420) (lf 8265042150715703230492) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 140746884644876) (lf 1695823) (lf 1695823)) (node (lf 141303419347121) (lf 8707863116264642429008) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1216014782356905990) (lf 1008913529384468508) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3825639449) (lf 7379535397975390371892) (lf 3825639449) (lf 3825639449)) (node (lf 16711868629) (lf 96766955749396) (lf 16711868629) (lf 16711868629)) (lf 68726792364093)) (node (node (lf 1253513) (lf 1135017070347386952) (lf 1253513) (lf 1253513)) (node (lf 9298023808194401632412) (lf 76974940848136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825364418591) (lf 7674728324857902694426) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751841)) (node (node (lf 12953313437) (lf 109962706092076) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 6936642381429482881036) (lf 1630279) (lf 1630279)) (node (lf 15503769766) (lf 7305793455477668479024) (lf 15503769766) (lf 15503769766)) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 8265042157312772997160) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 8191048001141289992206) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2056403)) (node (node (lf 14161240211) (lf 1008913530189774888) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9298194943326812946490) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 7305757411287486660628) (lf 16711753881) (lf 16711753881)) (lf 139104664395965)) (node (node (lf 15944730714125) (lf 1026943873429831776) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 84671522357256) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 129752707727386) (lf 70925010329681) (lf 70925010329681)) (lf 3326211)) (node (node (lf 3154452519) (lf 131954281152576) (lf 3154452519) (lf 3154452519)) (node (lf 4899528713) (lf 84671790792716) (lf 4899528713) (lf 4899528713)) (node (lf 8120999977) (lf 120958090969136) (lf 8120999977) (lf 8120999977)) (lf 3260741))) (node (node (node (lf 10134610055) (lf 15301959780) (lf 10134610055) (lf 10134610055)) (node (lf 106114751766697) (lf 9372062974519473537064) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 7305757407988951777294) (lf 14295916691) (lf 14295916691)) (lf 16712114357)) (node (node (lf 6641530511650192507012) (lf 1080971124630487086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33539064504349) (lf 8265096218100487585864) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846151899) (lf 114359142055956) (lf 16846151899) (lf 16846151899)) (lf 140754602934462)) (node (node (lf 103914386186389) (lf 1135039060579942512) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744817) (lf 8707655911099364409352) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821469) (lf 122058407919676) (lf 17248821469) (lf 17248821469)) (lf 3211535)) (node (node (lf 101166882300070) (lf 138555109113976) (lf 101166882300070) (lf 101166882300070)) (node (lf 936859236700815496) (lf 8191147079233580695564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722662957) (lf 9445624786226239815748) (lf 62129722662957) (lf 62129722662957)) (lf 3244369)))) (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 7315234829) (lf 8412490002516081475612) (lf 7315234829) (lf 7315234829)) (node (lf 8634058124478226382986) (lf 8191291194421656813580) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1974385) (lf 8191345269503022563398) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 1035935126880305176) (lf 1269899) (lf 1269899)) (node (lf 516153) (lf 9298113870836938735660) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 9445795893325266255886) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557138605) (lf 9150666049822886068324) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976811344076) (lf 140747824168986) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926621089857)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 140746616209416) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079493) (lf 1704016) (lf 134706081079493) (lf 134706081079493)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 8855401011470265925660) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 6936642382528994508814) (lf 6375989319) (lf 6375989319)) (node (lf 140753663525040) (lf 140752253354076) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 113811198828687) (lf 878296495940796446) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120705081) (lf 9371783757939645825076) (lf 8120705081) (lf 8120705081)) (node (lf 15101255833) (lf 114359142055956) (lf 15101255833) (lf 15101255833)) (lf 141304224768221)) (node (node (lf 10404224882845128286226) (lf 1026937276360065108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592303) (lf 6493893499862860808200) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862871) (lf 7674737332057157451802) (lf 140202833862871) (lf 140202833862871)) (lf 141304224555201)) (node (node (lf 12953297049) (lf 136350985551916) (lf 12953297049) (lf 12953297049)) (node (lf 127008023060679) (lf 8117234002149041668108) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040457) (lf 8707746005082144538672) (lf 6913040457) (lf 6913040457)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 13087522846) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446959) (lf 9150485872852442087464) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 103363622961166) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389599349)) (node (node (lf 46731190542357) (lf 878300894926897196) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 8855446067257749012544) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253129368) (lf 8191237155624174780436) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445872513900345000124)) (node (node (lf 51129237069837) (lf 1117015865977405536) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 108860778528776) (lf 17114325167) (lf 17114325167)) (node (lf 1585337444088922192) (lf 107763951239216) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3383707)) (node (node (lf 11745435815) (lf 123158724870216) (lf 11745435815) (lf 11745435815)) (node (lf 5436416009) (lf 107761535320076) (lf 5436416009) (lf 5436416009)) (node (lf 8120770601) (lf 7305793462074738245692) (lf 8120770601) (lf 8120770601)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912544936) (lf 6862999537914772619308) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 8117450176030667472910) (lf 1744981) (lf 1744981)) (lf 16443547861)) (node (node (lf 7822230220957683957892) (lf 1026927929504596020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860061) (lf 9298167929425630068808) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 120956211920916) (lf 1810525) (lf 1810525)) (lf 70927023841393)) (node (node (lf 121508719730843) (lf 1144052856904466556) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559293) (lf 7674728314962298044424) (lf 17248559293) (lf 17248559293)) (node (lf 17248821469) (lf 108864805060676) (lf 17248821469) (lf 17248821469)) (lf 3375385)) (node (node (lf 101166882300040) (lf 7084324427007554584600) (lf 101166882300040) (lf 101166882300040)) (node (lf 876611) (lf 7305757406889440149516) (lf 876611) (lf 876611)) (node (lf 13429788193594314407980) (lf 114362363281476) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3195245) (lf 548899) (lf 548899)) (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432077) (lf 8191345237617185357836) (lf 14027432077) (lf 14027432077)) (node (lf 70926084186193) (lf 122059079008326) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 147337511141389) (lf 1144021517937393688) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564857) (lf 9298167914032467279916) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 6936669407425293664276) (lf 14967038163) (lf 14967038163)) (lf 16846119099)) (node (node (lf 10268893321) (lf 1008916280780783688) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472877) (lf 9298276037806919712880) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298154428528259072156) (lf 8191147086930162090010) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304359002361)) (node (node (lf 10671546511) (lf 126455112319016) (lf 10671546511) (lf 10671546511)) (node (lf 11953940565910645915652) (lf 7305550241306580729868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134155788370116) (lf 1802332) (lf 134155788370116) (lf 134155788370116)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 97318524477583) (lf 9371954881531346681884) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989007) (lf 8191020979543525720078) (lf 14966989007) (lf 14966989007)) (lf 1153054011597390000)) (node (node (lf 927837191354310794) (lf 1008913529518686238) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622761) (lf 9298059832039456702516) (lf 12416622761) (lf 12416622761)) (node (lf 16711950549) (lf 1212436) (lf 16711950549) (lf 16711950549)) (lf 139105067049149)) (node (node (lf 87421711769747) (lf 1135023667417153620) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 7231790284410349322248) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 108861986488346) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9482770506747171700928)) (node (node (lf 105563720745112) (lf 102266661453876) (lf 105563720745112) (lf 105563720745112)) (node (lf 8486466154191170060422) (lf 6493947545257412608012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584145449) (lf 8191246178216592326704) (lf 7584145449) (lf 7584145449)) (lf 3408193))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678124) (lf 8855446054063609479208) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080978823360118984) (lf 120955809267726) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389566549)) (node (node (lf 83418980732527781374738436) (lf 1026927928967725100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 137451571470490) (lf 9298185939426093072448) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241869851) (lf 7674737328758622568468) (lf 6241869851) (lf 6241869851)) (lf 2089087)) (node (node (lf 51131384569877) (lf 1080989267981631588) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568176) (lf 129751499767816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490653) (lf 122057602613296) (lf 141302345490653) (lf 141302345490653)) (lf 3326217)) (node (node (lf 15503581351) (lf 131956428636256) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 122055186694156) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726115) (lf 9445615774628938547260) (lf 15906726115) (lf 15906726115)) (lf 3539273))) (node (node (node (lf 9740205143286557491204) (lf 17047249022) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1080969475564880040) (lf 8855247897879028072492) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916741) (lf 8117459183229922230286) (lf 14295916741) (lf 14295916741)) (lf 1693423836756607032)) (node (node (lf 5838725143) (lf 1144021519816441908) (lf 5838725143) (lf 5838725143)) (node (lf 35738221912093) (lf 8855473093253559795784) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555767837) (lf 129752305074196) (lf 53332555767837) (lf 53332555767837)) (lf 70927023808609)) (node (node (lf 12684861581) (lf 102265050841116) (lf 12684861581) (lf 12684861581)) (node (lf 17248559281) (lf 7674737322161552801800) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 129755526299716) (lf 17248821457) (lf 17248821457)) (lf 3490073)) (node (node (lf 7181131823) (lf 9297996766251510611992) (lf 7181131823) (lf 7181131823)) (node (lf 1679555) (lf 7674728317161321299980) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 120959433146436) (lf 139104396091627) (lf 139104396091627)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 8855301932278463594524) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611405) (lf 8707863078881247084556) (lf 15906611405) (lf 15906611405)) (node (lf 8657969201) (lf 8191345275000580702288) (lf 8657969201) (lf 8657969201))) (node (node (lf 918828891447050372) (lf 878304192388087836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564823) (lf 9150666019036560490540) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 8117261028144852451348) (lf 14430036119) (lf 14430036119)) (lf 70926889492573)) (node (node (lf 1253525) (lf 1080973869248479299) (lf 1253525) (lf 1253525)) (node (lf 139100905971869) (lf 76974940848136) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701911) (lf 7305757414586021543962) (lf 69825498701911) (lf 69825498701911)) (lf 141304358969537)) (node (node (lf 14966841503) (lf 139649252048936) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 78074720927756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 140752387571806) (lf 127008828350631) (lf 127008828350631)) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 96768768655502) (lf 9372062967922403770396) (lf 96768768655502) (lf 96768768655502)) (node (lf 14966972559) (lf 7231817309306648477710) (lf 14966972559) (lf 14966972559)) (lf 2056437)) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 9371810782835944980538) (lf 16711688377) (lf 16711688377)) (node (lf 16711852185) (lf 7674638249566820237332) (lf 16711852185) (lf 16711852185)) (lf 141304224653533)) (node (node (lf 8043618172539944263818) (lf 1035945575126450262) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 84671522357256) (lf 12953575611) (lf 12953575611)) (node (lf 9371950412022486253726) (lf 8191345245313766752282) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482761497348356702400)) (node (node (lf 123158188507288) (lf 105565599039546) (lf 123158188507288) (lf 123158188507288)) (node (lf 4899528773) (lf 7674539165976971395084) (lf 4899528773) (lf 4899528773)) (node (lf 8121098341) (lf 8191291214212866113584) (lf 8121098341) (lf 8121098341)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 132503030849709) (lf 8486529186987256873000) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 7231916388498450808846) (lf 1728595) (lf 1728595)) (lf 7852433461)) (node (node (lf 117108525703317) (lf 1144021519279570988) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738222026797) (lf 9372026958916594040896) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967087323) (lf 108861583835156) (lf 14967087323) (lf 14967087323)) (lf 141304358756543)) (node (node (lf 10537361549) (lf 1117019164512288870) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705568816) (lf 7305703361494888349704) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1843423) (lf 107764756545596) (lf 1843423) (lf 1843423)) (lf 3260685)) (node (node (lf 31339370061833) (lf 131956697071716) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399365) (lf 7231916387398939181068) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930667) (lf 7674737355146901635140) (lf 68727060930667) (lf 68727060930667)) (lf 3293515))) (node (node (node (lf 756688309476966532) (lf 878297595049787416) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1387172460663054356) (lf 8265006130714777223212) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 16443482325) (lf 8191291195521168441358) (lf 16443482325) (lf 16443482325)) (lf 2056315)) (node (node (lf 14429708439) (lf 1144021520219095098) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 8855464099248444571744) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839366271999406669852) (lf 103364428267546) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023611969)) (node (node (lf 121506572181645) (lf 125354795368476) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 8117504215927661133832) (lf 581699) (lf 581699)) (node (lf 15772475619) (lf 120959567364166) (lf 15772475619) (lf 15772475619)) (lf 3244315)) (node (node (lf 1342130966965370924) (lf 7895918118056491204636) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695939) (lf 9445615748240659480588) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 129755526299716) (lf 139104396091565) (lf 139104396091565)) (lf 3293533))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 7315267629) (lf 9297915703657241051164) (lf 7315267629) (lf 7315267629)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315)) (node (lf 9298240007368015970476) (lf 8707800060372300988486) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 900812294652502148) (lf 954870333587488792) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098981675520925844) (lf 8855337969871575646252) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330671253) (lf 120955809267726) (lf 121510330671253) (lf 121510330671253)) (lf 17114833147)) (node (node (lf 31337759285257) (lf 1035935129564659776) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399599773) (lf 9372063005305799114848) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218709) (lf 122056126218266) (lf 139103322218709) (lf 139103322218709)) (lf 70926889525313)) (node (node (lf 52228882915343) (lf 92369580261406) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 122054918258696) (lf 1728707) (lf 1728707)) (node (lf 6778806341) (lf 120960238452816) (lf 6778806341) (lf 6778806341)) (lf 3490079))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 129754989961356) (lf 9298059818845317169180) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465223) (lf 5682263785514463297550) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 122059750096976) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1216014783430647814) (lf 1026927927893983260) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8120639541) (lf 7896044232040197341236) (lf 8120639541) (lf 8120639541)) (node (lf 14430150809) (lf 103364025614356) (lf 14430150809) (lf 14430150809)) (lf 114852675792889672658288700)) (node (node (lf 1515673) (lf 1144024269602144328) (lf 1515673) (lf 1515673)) (node (lf 9298010295745849426076) (lf 9445363544462503018504) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658228184424664186958) (lf 8191237158922709663770) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224751809)) (node (node (lf 15100797085) (lf 123156845821996) (lf 15100797085) (lf 15100797085)) (node (lf 56630687899719) (lf 7231790286609372577804) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008761233574) (lf 7674728336952530599984) (lf 127008761233574) (lf 127008761233574)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3309953) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 8412616109902717845544) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791076936) (lf 8707556835206096961550) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1859795)) (node (node (lf 945840594210685075) (lf 1026927928699289640) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4094124059) (lf 8412616123096857378880) (lf 4094124059) (lf 4094124059)) (node (lf 1008923978503880856) (lf 8117414150532183326740) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139104127525053)) (node (node (lf 33537051025429) (lf 1035951072684589152) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325087) (lf 96766150443016) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 9445795899922336022554) (lf 70925010313297) (lf 70925010313297)) (lf 3416479)) (node (node (lf 6912548903) (lf 136352327729216) (lf 6912548903) (lf 6912548903)) (node (lf 5436416069) (lf 9445426597056309575692) (lf 5436416069) (lf 5436416069)) (node (lf 6778593321) (lf 8707863098672456384560) (lf 6778593321) (lf 6778593321)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 15302418532) (lf 11208351879) (lf 11208351879)) (node (lf 132503030833321) (lf 9372080988917983051816) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 103363622961166) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 7822122132367603810436) (lf 900827139937992756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570860085) (lf 8855392028460266979400) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070875) (lf 9445669795834234535956) (lf 14967070875) (lf 14967070875)) (lf 140204511576254)) (node (node (lf 121506572230805) (lf 1144046259834699888) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559295) (lf 96766150443016) (lf 17248559295) (lf 17248559295)) (node (lf 1843421) (lf 129754989428796) (lf 1843421) (lf 1843421)) (lf 3244303)) (node (node (lf 96768366002312) (lf 139654620758136) (lf 96768366002312) (lf 96768366002312)) (node (lf 745551) (lf 8707655913298387664908) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 8117504248913009967172) (lf 68726792429613) (lf 68726792429613)) (lf 3260753)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 33538393350157) (lf 8486276978811053899804) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432133) (lf 8707800028486463782924) (lf 14027432133) (lf 14027432133)) (node (lf 8657969261) (lf 8707854103567829532742) (lf 8657969261) (lf 8657969261))) (node (node (lf 1155085) (lf 1080971123154092056) (lf 1155085) (lf 1155085)) (node (lf 466967) (lf 8855401020266358947884) (lf 466967) (lf 466967)) (node (lf 1540282755446358038) (lf 140747018862606) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 17114816747)) (node (node (lf 1261038683667218440) (lf 1144021520621748288) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557138589) (lf 9298240002412830916708) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265136760400524181660) (lf 7231916395095520575514) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926620958785)) (node (node (lf 10671579279) (lf 117659019165736) (lf 10671579279) (lf 10671579279)) (node (lf 11953940565910847266882) (lf 78074720927756) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1099008066820260036) (lf 140751448047696) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326251))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3288719375) (lf 9371909845535072895004) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 7305577264003856629774) (lf 5302181903) (lf 5302181903)) (node (lf 132506990543024) (lf 129757271130206) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 783713206178758790) (lf 878300893987373086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825541145) (lf 7379562419573154644020) (lf 3825541145) (lf 3825541145)) (node (lf 16711868617) (lf 120956211920916) (lf 16711868617) (lf 16711868617)) (lf 141304224768189)) (node (node (lf 10404368998033204142098) (lf 1035944475614822484) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592287) (lf 7674485120582419595272) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 8117459189826991996954) (lf 140202833862815) (lf 140202833862815)) (lf 141303956250817)) (node (node (lf 15100780697) (lf 138550008840236) (lf 15100780697) (lf 15100780697)) (node (lf 8486466157489772093634) (lf 8707529812508821061644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6913040425) (lf 107763951239216) (lf 6913040425) (lf 6913040425)) (lf 3326269))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 8265096200508301541416) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 107761669537806) (lf 132506252353737) (lf 132506252353737)) (lf 8121131093)) (node (node (lf 46730922074117) (lf 878304193461829676) (lf 46730922074117) (lf 46730922074117)) (node (lf 104466222637210) (lf 9150593972437638709312) (lf 104466222637210) (lf 104466222637210)) (node (lf 1117015867118911640) (lf 8707745989688981749780) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445872513899808129212)) (node (node (lf 51131384569883) (lf 1135030264486920288) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325151) (lf 114358336749576) (lf 17114325151) (lf 17114325151)) (node (lf 1585337444088905808) (lf 108863462883376) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3178761)) (node (node (lf 11342766215) (lf 125357748158536) (lf 11342766215) (lf 11342766215)) (node (lf 12101424440460528091144) (lf 108861046964236) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925227) (lf 8117450201319434911804) (lf 1925227) (lf 1925227)) (lf 3227975))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (node (lf 8855301943827497320616) (lf 7084360466799689891884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51132995510293) (lf 8707745986390446866446) (lf 51132995510293) (lf 51132995510293)) (lf 16443547829)) (node (node (lf 7822230220957885309060) (lf 1080971125033140276) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738221977645) (lf 8486529204579442917448) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605909) (lf 9445723839029763080212) (lf 68725718605909) (lf 68725718605909)) (lf 70927023841377)) (node (node (lf 10537312397) (lf 131951596797976) (lf 10537312397) (lf 10537312397)) (node (lf 12953526449) (lf 8117450172732132589576) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 114362363281476) (lf 17248821457) (lf 17248821457)) (lf 3408153)) (node (node (lf 7181033517) (lf 8264916047727113371672) (lf 7181033517) (lf 7181033517)) (node (lf 876635) (lf 8117414146134136815628) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 9445669822222513602628) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490133)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244397) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103915728511117) (lf 7379508363183486566428) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832738501) (lf 8707854071681992327180) (lf 14832738501) (lf 14832738501)) (node (lf 70926084186161) (lf 9445732873716808532038) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1206988891270258692) (lf 878288799225069596) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515687) (lf 9371954890327439704108) (lf 1515687) (lf 1515687)) (node (lf 14430134471) (lf 7231817312605183361044) (lf 14430134471) (lf 14430134471)) (lf 9372081034554964132026)) (node (node (lf 1253527) (lf 1026930679290298440) (lf 1253527) (lf 1253527)) (node (lf 139101174472861) (lf 9372063014101892137072) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976408625308) (lf 8707655920994969059354) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002353)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 7674485122781442850828) (lf 117111747322053) (lf 117111747322053)) (node (lf 134156258156740) (lf 140752253354076) (lf 134156258156740) (lf 134156258156740)) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 8855464061865049227292) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448463) (lf 8707529813608332689422) (lf 14027448463) (lf 14027448463)) (lf 958547)) (node (node (lf 7600842271574514024582) (lf 1026927928028200990) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622745) (lf 9298239976024551850036) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 140747421515796) (lf 15101239449) (lf 15101239449)) (lf 141304224719085)) (node (node (lf 102815008792731) (lf 1144030866671910996) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 7305577260705321746440) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161194654) (lf 8117504225823265783834) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482770506747171569856)) (node (node (lf 123155906789528) (lf 105565196386356) (lf 123155906789528) (lf 123155906789528)) (node (lf 8486466157489704943750) (lf 6936669403027247153164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016393) (lf 8707755012281399296048) (lf 8121016393) (lf 8121016393)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 13087752250) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333661736) (lf 9150593959243499175976) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670284) (lf 122055320911886) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8389566517)) (node (node (lf 83418980840616371454885892) (lf 1080958477897957420) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 137451705688218) (lf 9298194946625347829824) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087579) (lf 8117459186528457113620) (lf 6376087579) (lf 6376087579)) (lf 1720445434923532350)) (node (node (lf 51131384569869) (lf 1117018065000661092) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241712) (lf 1114120) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321437) (lf 129754184122416) (lf 15101321437) (lf 15101321437)) (lf 3178765)) (node (node (lf 15503515783) (lf 136354475212896) (lf 15503515783) (lf 15503515783)) (node (lf 14027399367) (lf 129751768203276) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 8117459208518689669180) (lf 16846266603) (lf 16846266603)) (lf 3162443))) (node (node (node (lf 9740205152082650513412) (lf 878287699444989976) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1080969475564863656) (lf 9297969755648862617644) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14295916693) (lf 8191246159524894654478) (lf 14295916693) (lf 14295916693)) (lf 17249018101)) (node (node (lf 14429659287) (lf 900827140340645946) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 9150620998433449492552) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057693) (lf 9445795896623801139220) (lf 68725987057693) (lf 68725987057693)) (lf 70927023808577)) (node (node (lf 14832345229) (lf 105563585773596) (lf 14832345229) (lf 14832345229)) (node (lf 9445602264933595545776) (lf 8117459179931387346952) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1605700) (lf 6913040483) (lf 6913040483)) (lf 3522841)) (node (node (lf 7181131811) (lf 8855446045267516456984) (lf 7181131811) (lf 7181131811)) (node (lf 1794253) (lf 8117450174931155845132) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 9445723865418042146884) (lf 139104127639725) (lf 139104127639725)) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 103365905588364) (lf 9150449837458353291292) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832738445) (lf 122055186694156) (lf 14832738445) (lf 14832738445)) (node (lf 7583965233) (lf 8707854109065387671632) (lf 7583965233) (lf 7583965233))) (node (node (lf 918828892453707914) (lf 900805696709787676) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1368215) (lf 9298239971626505338924) (lf 1368215) (lf 1368215)) (node (lf 999917328870719638) (lf 8707556838504631844884) (lf 999917328870719638) (lf 999917328870719638)) (lf 70926889492541)) (node (node (lf 101715094446217) (lf 1080973874818842696) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100905906333) (lf 7305541231908302716936) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690001951) (lf 8117414153830718210074) (lf 53332690001951) (lf 53332690001951)) (lf 141304358904033)) (node (node (lf 105014032031887) (lf 98967589650476) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 9445372553860781031436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503999174) (lf 1933420) (lf 15503999174) (lf 15503999174)) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 104465417232526) (lf 9371702681051725103134) (lf 104465417232526) (lf 104465417232526)) (node (lf 999913480378695822) (lf 7305604285601620901902) (lf 999913480378695822) (lf 999913480378695822)) (lf 2007267)) (node (node (lf 10403094675) (lf 878296496611885096) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 9298059835337991585850) (lf 12416524441) (lf 12416524441)) (node (lf 16711950537) (lf 8707655917696434176020) (lf 16711950537) (lf 16711950537)) (lf 141304224653501)) (node (node (lf 8043618171440365453450) (lf 1117010368419266646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575599) (lf 7231817306008113594376) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 120956614574106) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 123158188490904) (lf 131953878499386) (lf 123158188490904) (lf 123158188490904)) (node (lf 40136939708425) (lf 8117261023746805940236) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584129097) (lf 8707800048277673082928) (lf 7584129097) (lf 7584129097)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 9150611973642008690728) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 8117360104038119899150) (lf 5839167571) (lf 5839167571)) (lf 16980582645)) (node (node (lf 117110136316053) (lf 900827139535339566) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026781) (lf 9298276011418640646208) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853203) (lf 8117504222524730900500) (lf 14832853203) (lf 14832853203)) (lf 140754603163870)) (node (node (lf 12684861595) (lf 1135033563021803622) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664571351088) (lf 7674638242969750470664) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15101321425) (lf 108864268189756) (lf 15101321425) (lf 15101321425)) (lf 3293453)) (node (node (lf 3288670217) (lf 136355548954736) (lf 3288670217) (lf 3288670217)) (node (lf 114912455598217) (lf 7305703363693911605260) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478821) (lf 8117459212916736180292) (lf 68726792478821) (lf 68726792478821)) (lf 3342667))) (node (node (node (lf 900803497552822404) (lf 878300893584719896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916265447573) (lf 8412580083304722071596) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 8707800029585975410702) (lf 14832803989) (lf 14832803989)) (lf 8523849851)) (node (node (lf 14429642887) (lf 900827140743299136) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 8855473106447699329120) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839492374438441861148) (lf 107762474844186) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889590897)) (node (node (lf 121508719730837) (lf 131951865233436) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 114358336749576) (lf 680003) (lf 680003)) (node (lf 15504007331) (lf 122059079008326) (lf 15504007331) (lf 15504007331)) (lf 3277083)) (node (node (lf 1342130966965354530) (lf 8264852999531353325596) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794255) (lf 7674737324360576057356) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 9445795923012080205892) (lf 139104127590573) (lf 139104127590573)) (lf 3342685))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 4094009357) (lf 6641602571436743295004) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 9445624755439914237964) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 114362497499206) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155211) (lf 1008913529116033048) (lf 1155211) (lf 1155211)) (node (lf 134152768102548) (lf 9150485875051465343020) (lf 134152768102548) (lf 134152768102548)) (node (lf 134705007206549) (lf 8707863079980758712334) (lf 134705007206549) (lf 134705007206549)) (lf 16980599019)) (node (node (lf 1261021641035644936) (lf 1080971125838446656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139100906021037) (lf 8855473108646722584676) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218653) (lf 129752707727386) (lf 139103322218653) (lf 139103322218653)) (lf 70926889394241)) (node (node (lf 52231030431759) (lf 94569274638376) (lf 52231030431759) (lf 52231030431759)) (node (lf 1859779) (lf 129751499767816) (lf 1859779) (lf 1859779)) (node (lf 7315693637) (lf 122059750096976) (lf 7315693637) (lf 7315693637)) (lf 3162411))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1062952877965025420) (lf 8855392004271011168284) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 81373390077966) (lf 6376005711) (lf 6376005711)) (node (lf 141303419117745) (lf 122060555403356) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1216014783430770703) (lf 1080971123422527516) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4362543145) (lf 8264979113515059462196) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 107762072190996) (lf 15101255881) (lf 15101255881)) (lf 114852565098911132447113276)) (node (node (lf 32437673631771) (lf 963886881576763476) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808193998979228) (lf 5682236760618164142088) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 105784551419033653416149022) (lf 107762474844186) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224686305)) (node (node (lf 12953313433) (lf 125355869110316) (lf 12953313433) (lf 12953313433)) (node (lf 98530627489893313900199942) (lf 7305577262904345001996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584145509) (lf 8117450194722365145136) (lf 7584145509) (lf 7584145509)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622121) (lf 8486403086197690269736) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884099144) (lf 84671925010446) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 137455329886418)) (node (node (lf 1220629) (lf 1080971124227833896) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025091610) (lf 8855337980866691924032) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1117015867253227672) (lf 7674728321559367811092) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445872513900345131228)) (node (node (lf 51129237069845) (lf 1080987063388209219) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325179) (lf 103363220307976) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348688) (lf 140747824168986) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795)) (node (node (lf 6912598055) (lf 138551351017536) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 96766418878476) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098313) (lf 122057602613296) (lf 8121098313) (lf 8121098313)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 6862972516317008347180) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 7305793436785970806798) (lf 14430134419) (lf 14430134419)) (lf 16980549845)) (node (node (lf 7822230220957885309074) (lf 954870335466537012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064438813) (lf 9298113886230101524552) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846119067) (lf 8191345242015231868948) (lf 16846119067) (lf 16846119067)) (lf 2105473)) (node (node (lf 103914386186381) (lf 1135043458626453624) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559225) (lf 103363220307976) (lf 12953559225) (lf 12953559225)) (node (lf 141302345474257) (lf 1540156) (lf 141302345474257) (lf 141302345474257)) (lf 3326223)) (node (node (lf 101166412513416) (lf 139654889193596) (lf 101166412513416) (lf 101166412513416)) (node (lf 876623) (lf 96766418878476) (lf 876623) (lf 876623)) (node (lf 13429788193594314408036) (lf 8191291225207982391364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3539297) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 8855211860285916020764) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832771277) (lf 114358605185036) (lf 14832771277) (lf 14832771277)) (node (lf 7584194641) (lf 120959567364166) (lf 7584194641) (lf 7584194641))) (node (node (lf 147336437276676) (lf 1116999920173121560) (lf 147336437276676) (lf 147336437276676)) (node (lf 516119) (lf 8412724198492798189612) (lf 516119) (lf 516119)) (node (lf 1540278906820018198) (lf 84672327663636) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 17114816731)) (node (node (lf 1261038683667202056) (lf 954873085252239432) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 139101174472885) (lf 9372026978707803340900) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811344028) (lf 7305703371390492999706) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926084087873)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (node (lf 11953868501719538221060) (lf 6493893502061884063756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134156258156770) (lf 122060555403356) (lf 134156258156770) (lf 134156258156770)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 8855446047466539712540) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 7674512145478718750734) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011597390000) (lf 140752387571806) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8120639513) (lf 8412580087702768582708) (lf 8120639513) (lf 8120639513)) (node (lf 14430052505) (lf 122055723565076) (lf 14430052505) (lf 14430052505)) (lf 139105067180253)) (node (node (lf 10404369013426501156891) (lf 1080980471888609364) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523358271) (lf 8707502788712033533960) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 8191246166121964421146) (lf 140202699579551) (lf 140202699579551)) (lf 141303419248833)) (node (node (lf 15101075613) (lf 139649520484396) (lf 15101075613) (lf 15101075613)) (node (lf 7896134315035445444742) (lf 81373255860236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098343) (lf 7674737344151785357360) (lf 8121098343) (lf 8121098343)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491191848) (lf 8412670153098246389800) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8855446076609906966728) (lf 108861181181966) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121131061)) (node (node (lf 46732801155093) (lf 954870334929666092) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451705696443) (lf 9371954901322555981888) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 107762072190996) (lf 1794139) (lf 1794139)) (lf 9335178535360133824700)) (node (node (lf 33537050976269) (lf 1144037463741677664) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 120955406614536) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 114361021104176) (lf 15101321437) (lf 15101321437)) (lf 3211529)) (node (node (lf 15503532199) (lf 131954818023496) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614661) (lf 114358605185036) (lf 114912455614661) (lf 114912455614661)) (node (lf 893035) (lf 8707746011679214305340) (lf 893035) (lf 893035)) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 16644595832) (lf 40134926082057) (lf 40134926082057)) (node (lf 1080961229026328744) (lf 7822230229749414133804) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308438262509879316) (lf 107761669537806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443416757)) (node (node (lf 2080579607) (lf 1116999922052169780) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977629) (lf 8855464086054305038408) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 8707863083279293595668) (lf 68725718605853) (lf 68725718605853)) (lf 70927023841345)) (node (node (lf 12684861589) (lf 92369446043676) (lf 12684861589) (lf 12684861589)) (node (lf 141300197695665) (lf 8191237149027105013768) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843409) (lf 120959433146436) (lf 1843409) (lf 1843409)) (lf 3424537)) (node (node (lf 3959791651) (lf 8855211858086892765208) (lf 3959791651) (lf 3959791651)) (node (lf 1486246157188972610) (lf 103363488743436) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13429788193594314358828) (lf 8191345268403510935620) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 7379535384781250838556) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480325) (lf 120955675049996) (lf 15906480325) (lf 15906480325)) (node (lf 62129722499121) (lf 129755660517446) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515671) (lf 8855464070661142249516) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 7305604288900155785236) (lf 14967038151) (lf 14967038151)) (lf 2072701)) (node (node (lf 10268876937) (lf 1035937878545055816) (lf 10268876937) (lf 10268876937)) (node (lf 103915996946589) (lf 9372081028500401651824) (lf 103915996946589) (lf 103915996946589)) (node (lf 1826911) (lf 96767358402586) (lf 1826911) (lf 1826911)) (lf 141304359002305)) (node (node (lf 12819095695) (lf 136350717116456) (lf 12819095695) (lf 12819095695)) (node (lf 125908377215173) (lf 8117206980551277395980) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 129757271130206) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 855780697969049742) (lf 9298239962830412316700) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 81373390077966) (lf 14966972615) (lf 14966972615)) (lf 1007699)) (node (node (lf 1204243) (lf 1080971123556745246) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 7896071256936496496698) (lf 16711622837) (lf 16711622837)) (node (lf 16711852233) (lf 7231916391796985692180) (lf 16711852233) (lf 16711852233)) (lf 141304224719069)) (node (node (lf 6862900449933387776138) (lf 1008923977362178134) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341871) (lf 8191020976244990836744) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161129118) (lf 8191291202118238208026) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506746634698944)) (node (node (lf 1008911880251736216) (lf 131953475846196) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1646665) (lf 7231817308207136849932) (lf 1646665) (lf 1646665)) (node (lf 8121016361) (lf 108863462883376) (lf 8121016361) (lf 8121016361)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 4764803079) (lf 4764803079)) (node (lf 97318524526761) (lf 9298167911833444024360) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670280) (lf 129751902421006) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 7852564565)) (node (node (lf 117108525670547) (lf 1080971124496269356) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 9150666030031676768320) (lf 1548349) (lf 1548349)) (node (lf 6107586587) (lf 8191246162823429537812) (lf 6107586587) (lf 6107586587)) (lf 14093889002893577273406)) (node (node (lf 10478164998020038606868) (lf 1135032463510175844) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601592) (lf 140746616209416) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321425) (lf 1441840) (lf 15101321425) (lf 15101321425)) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 138553498501216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614601) (lf 1146892) (lf 114912455614601) (lf 114912455614601)) (node (lf 137454793089250) (lf 108864268189756) (lf 137454793089250) (lf 137454793089250)) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 878288798956634136) (lf 110512261111941) (lf 110512261111941)) (node (lf 1387172460931514421) (lf 7084387488397454164012) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 121510330785941) (lf 108861181181966) (lf 121510330785941) (lf 121510330785941)) (lf 17249018041)) (node (node (lf 10671546515) (lf 1080971125435793466) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311901) (lf 9150666034429723279432) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 140747421515796) (lf 68725718556701) (lf 68725718556701)) (lf 70927023743073)) (node (node (lf 14832607389) (lf 109961632350236) (lf 14832607389) (lf 14832607389)) (node (lf 1597507) (lf 108860778528776) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 140750642741316) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 1342104577880981538) (lf 9298239960631389061144) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925325) (lf 8707745985290935238668) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 8707863109667572662340) (lf 139104396091621) (lf 139104396091621)) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 129754989985965) (lf 9371810766343270563868) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906480269) (lf 129751768203276) (lf 15906480269) (lf 15906480269)) (node (lf 70926083956785) (lf 120960238452816) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7527046286980775231620) (lf 900827138327379996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104465954029718) (lf 9372080991117006307372) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101255893) (lf 84672327663636) (lf 15101255893) (lf 15101255893)) (lf 70926889361469)) (node (node (lf 10268876937) (lf 1117002668079775816) (lf 10268876937) (lf 10268876937)) (node (lf 9298023808194401697964) (lf 8117197971152999383048) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701855) (lf 103364428267546) (lf 69825498701855) (lf 69825498701855)) (lf 141304358904001)) (node (node (lf 8191210140077751713934) (lf 102266124582956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 5682263784414951669772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503999142) (lf 140753327095916) (lf 15503999142) (lf 15503999142)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 855780697969049742) (lf 8855337962174994251806) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 7674539167076483022862) (lf 1712209) (lf 1712209)) (lf 2007251)) (node (node (lf 14161191059) (lf 900827139132686376) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 9298122885732774887482) (lf 16711622825) (lf 16711622825)) (node (lf 15101141145) (lf 96766955749396) (lf 15101141145) (lf 15101141145)) (lf 141304224522429)) (node (node (lf 8043618172539877081226) (lf 1135024766928781398) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 8117261021547782684680) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051153) (lf 8707863086577828479002) (lf 53332690051153) (lf 53332690051153)) (lf 3252619)) (node (node (lf 15167963299) (lf 138550948364346) (lf 15167963299) (lf 15167963299)) (node (lf 5436416071) (lf 8191048000041778364428) (lf 5436416071) (lf 5436416071)) (node (lf 7584129065) (lf 114361021104176) (lf 7584129065) (lf 7584129065)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 15033524320) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849705) (lf 9150620980841263448104) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 8707655914397899292686) (lf 14430150867) (lf 14430150867)) (lf 16712114405)) (node (node (lf 117108525670533) (lf 1008913530592428078) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723839311931) (lf 9372062987713613070400) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846135515) (lf 8191291198819703324692) (lf 16846135515) (lf 16846135515)) (lf 140754603163838)) (node (node (lf 14832345243) (lf 1117024658312331376) (lf 14832345243) (lf 14832345243)) (node (lf 12953575613) (lf 8117360100739585015816) (lf 12953575613) (lf 12953575613)) (node (lf 17248821471) (lf 114361826410556) (lf 17248821471) (lf 17248821471)) (lf 3326221)) (node (node (lf 97318121824393) (lf 138554572243056) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490495625) (lf 7674638245168773726220) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 8191246189211708604484) (lf 68726792478765) (lf 68726792478765)) (lf 3178833))) (node (node (node (lf 900812293645844612) (lf 878304192119652376) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460757) (lf 9298023798844391161900) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416773) (lf 114358739402766) (lf 16443416773) (lf 16443416773)) (lf 8389615723)) (node (node (lf 7895918115861830975622) (lf 954870336271843392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95509714830349899919622172) (lf 9150666047623862812768) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12839492372788973043740) (lf 108861986488346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889590881)) (node (node (lf 121508719730829) (lf 136349911810076) (lf 121508719730829) (lf 121508719730829)) (node (lf 811075) (lf 8191345235418162102280) (lf 811075) (lf 811075)) (node (lf 15772442787) (lf 129755660517446) (lf 15772442787) (lf 15772442787)) (lf 3293467)) (node (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 8117459182130410602508) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167116) (lf 140750642741316) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p26450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd447a94d3b857206f25dfcd3b182605345df4d3b8292055469d4fc38d4617aa7a9c03903ba0244737825494cb00e47a94a6194c2295c3798a649f830d2c11c4fbf8d9a088c54e4fbd80b63eee023807a9f730d141684fb7824606ea7dac11b03693ece09281ba9f6336042128d8a9f5f117c3234fad83ba39727d5c131001e07f23c2c80d0f093ea602085870e7d3e9e27d8fa58fee1f82409c813106a1f827d1c10103753c0673385871e013e864088e669f3f00fc0218bf09f3b02e40984f9b905620223bbc77710661ef27ccc1cb04713dc620e8f709f2f016c0584f1f89b63c7a7cac05b008a01fa7c9c5630a213e4605c82c502613e3e25187349f1b0e0402483df07393e2e70387eb884e384a3b6c76d0fd53e2610285ea9ee3021c7b84f87881e15a42284f8583ba2d2a7b8c1751ee13e0e31e86410d9d3e061118a0e9eff1a2c1674f7d88163dee1c386469ef304040384f77845a094a7bac54109f93dce7a081ba9ee3087c04e475f8f5e1d7a7b7c10100e53db60a480929ed711e428647f7906a1fda7b4c0891ebe005c0574f6789b614da7b0c0871ec13d961a881dd04a93d8e0448f6180b602ba7afc41d01123d760ba80989eb700e40484f59889609543c987e69eaf0f9c79e4f558b0e36727a9c08f0eaa1d5c41988350eee1d3c096800900e93d462138e269e9f05dc0de4eff82863bfa7a6c03900e91df640d877c8d5b1ab435c86469e9719dc2654f3d9e7a02427a4c11b1e8f12040724f438d463d0a7a2c3f907e202ba7a1c21302aa17ac72480928ff7205c3fd4f4186ca0dc414f4f3f811e3cf672485ea9e7707744c54e71807207747384f3983b2095279bc6750c8d3cd62138df88f27200c3c94f3386e21cea77dc0411df53cc60278415090a0e6a797c193032e0a7a40bc803102d14e620c809e8a6b14e41fe85349e5b0ffc203853296670d1c5994f2b80920f7c1cf40d981b23ca615a82849e4f15c40de47338e6612cc39b4f2580e61d863b088330e993c8e08d81bc9e430a5c149819e9e3f155428847dd8fba0fba78ec7bf0fc13c6e02080911e33111478bc75f0f5e1fa278ac5650a213c4e1a282cc9e231d6403a8751904a1d42761c46b0a1520f6761883c9e1f1d8c786c83510251ece3d982789e17132c26287191e1319847664f07824e0b1a41fc83f10793c1626a818502593c0e77c80908f7f20d43df4f01902a0e4277fc0b9011e3bf60968e4f0ea93bee047838f1df31d7c3d787c69def05dc2884ef59caa028a416c11f00f91e6641687989de7033c13c47a7907e1e9a778c2931da13bbe0e582370526078a776c14b192916860e785a0803300a400c8eb48a5714ac370829b09391d163a282789dd7008400c8ee9824601f2200c40107f23b9e1f084509dcb125c2994ee387c207a2770c4710c8d3b7e1a58edd8396090276dc6430d953b661598ed78cd20a0a76ac1710a193b4e15f8ea09da30a640f14ecf85c2358a766c2bf0cf13b2e08d80e28fdf3b0c3f7479d82a62ef23a4c7490f393b2634286dc9d8f20e43f54ec5861e0ac433482849d8720fc4134ec18d220b5275fc2b106e93af62fd86cc8f6b1ed4415c82d10553aee3428eb9869a1b7a75bc2b1050933162fd82228f2f1e5c41445478eea151c3a4880e9927324c0a58cc48f731d243dc4eb582360392759c14318253ac6091807a9d5f15842864ea39d4604323b7c82d0edd3ab633182b70cf13aae06781088edb20e43b6474b8fde1d2c3b581089d533a443b54ea78f2e1db23d9c7b30f2f20e43cb4b338d221b823cfc74b0f3e0a423a2c7970e8a1db4084406f80de2ccc1dd8b349cb304241488e590ed53a960e985a29d471dbc41687b49d43197433c4e9f8cda0a1a1a9c7b106a51dce1a586e28e8f1d1c3b94e9d969a0ee45a44e9b8d22191a74cc11f010138fe3488e3e9d2f355474ac20b178d3a4e10585cf0bd53a4641f87ee847b1a1436f423b84760a6411e4e8f8aca046c746c17103791da640d87688da3138409c46cd8da218ec3664e8b8d160b4a744c6410b1d3a1e33386ce8b2b07442be859e8b23164431e859496072b3c581870b16093a16149829903cd2c4e56b8b130dde2c52741c175009a0262740c16d06df021c025809886c70dbc1b1829e9cff125c1d74815902a39f641287c09cf70a641ba417b883a012c0bd80989c7b013471e43b187060ec273cc087009a106404d4e7785720af40dd41eb839e168a0f2c1e5052a07aa058c089016139d60e98e738aee167a738c09104a239be3ab88350f2139b604480af016201fc03e80fb06920af47204e5d87863972735c6111ccd391e0438e468f0f20cc3c34e6986f2161c01e83908e7f02443ac873f0f820e42733c5870bd1399627e8e638eb61e2e40d87f88e831d043c54e618c4a11523c4c8350f11397e0528e4b9c961e2272ec05700e9207e41c881e8f9320cc3e44e5b8b9e17a23cac2910f2a396641f879e84df08a4305826e9caf01640524e558eaa394e41987609ca3044c14f4e4f90661dda726c7791c9720d43b14e49902e200c3ae4e478826026a722c435016111661fb83ff08a1115e22b83f108b1202e406880a9c8711742464e41839e0a7a71fc34705a938f620c839c86b70cb41ad4e3b83a6169271cc5a70b562bda71bc1cf0b3d38d624e80f5099938ce15082d906a9) (q (ReplayFast.packedGroup 6 0x1b042438512a1c70d147bf4e339c66191a870c05500e5437e020858721bb433c04750db808a026286cc41f0432027286bcef9206943560c28824a19b433472b50d381c619bc07250d1833210ec7b150cf9df20e42866c76321971d5c04850c98baa174c32350c7808242e611690b91cad40c6071903101c943160c88138a18702e40a18f04a1833f3c32385d5081542fe1c08417081542b68568fc89e8f013c7a350bd897606f2854c42f215138ce05f846881db3f24719874c81cf03b400d80e68ba317440fd50bb9eb63f2c7a650b98ec642de3ab90b584060242859c125037942b63a787572159374e36086af1f9e374c32350b1831a40f2857c3431efd42b61018f5aa15705442368efa9e93013c7a450a9830a028a853c39d0736102c2c4858b08c2138c32350a5857e078a839c04920e5428e1ef807ca1433bf403d509f88361aec2ff509d8016029284dc049024641ca84cc46d071d425e42287630eae024a84ac2191cf1140628184db09be14043728736a1271d5404a50918e761ce434286e4a11f0d1c34886e4a11b0fc41ff8602a11708a4128498783ca261a844cf2f015e02cc0318235053d421e0578063053d421624083a0a02307741e4807520220e3a841c5d50ba63946239847f0c8d04860908e50a1031f1c83fc75f011d41f61d3838f0f921ef283dc06107b201fa83cc0490902417a7eecfdd0f9541de33386caa0eb087c04b5065a0ca41c2824c0432091118e23180c4a0e70f4c030807ca0e302e40a3812ca0df394c051506d9efe3c52835c175083a0272834c69b0c2a17ba833c5dd09fd41963bb9034a0c7008c03e50618cd6163a82fc3df0735417634d86150bd541661029058a0b7125c1d64fa3869e3e8a82cc22d20ae1d8c05250578f12173c11687d5002607e200ac0150fb93ea62e787d49cbf08b472f8fa8a0ab0fc404c5053877a0e3a828c1230105413e3a18810a09b005c057504b9fd601ea824c5e9102a40d2823c743102239aa822c419009a0262821c373036541061b981baa07f16f42df8074a07b0564815503b846a0b3a81cc151007e025281bc04f07413ece0ac8fb2a06b11b41c950338cbe15dc2c7411382263bf2817ce4f09a640bc09650318cde0a0a817c0110e8540b62698f9ca05702f409c4ff986c23fe2814c039011d3eee08b8fba890b105402784850741409e2e78742a04b1354412502380aa028a810c2111eb53f8602a80a49fb710e403380b49f6702f40724fa98b9e08b40fd4f8b8d220d1c1674009830a3c1400480a29dfb077c0f0829e9cff10e403380ae9cdb0db47d94e3980aa1d5472980a49c67394c422c22d1cad20e6729883780aa20d611680a49067016c736473f80821cfa412c03f1df9208e2128fe0904310947ed4085884a021240ec3791f51203621b8e7e871f0de41c7439386f20e4a1c6c37907190e461bc839087530dec1d448038b5238e21d3c37b074d1fae1948e328f773e2c3d7c4250fd51eae3dd87aa8eeb1eec3ba40158f5e00523d6c7af0f591e363d7878c8f031ebc3c047678f5e1d9a3eac8350fa91fce40687f28fdb20343f647d1901a1f423c1c80d0f051f3e40e87ce8fff20e441b47db900621123e6c8250f991d0e41987428e7b20cc39e47d990661ffa31cc8230c711f5e410863887df1f641f747d58fae0fba3d1c7db07dd1d0e3ea83ee85231e8c14840158e86005239ec73d0029407e1bc83c90b0e00f47f3501d82b602641fa81389caf10b472b501b80920e72795c3811e5510062b784008a73021c29c46d181161b4209dc08b027504de0458136827b022c09e413f811604fa734c3c91cd10ed61c183b4875b0e0c1d640ad811202b205ac089016904e6045813888d30e14234409d810e027204fc087013d025e043809687370e041cd43b387060eca1d7c383075d16061c3858087330e041cc43a187020e821cfc381073d0e761c0839c8167022405940af811202ba722c0891c89026e043809a8133021c04c4f3187023cc280cc4351ec5405e3908ed282f7021c0bd4e3d870238f240dc46b0a19200640d88009dfb050c05c8efd012940560308117008e404e1ec807ca0231efc3a7500f89c240362b28f6a9f9f137c7e74ff786f23fda805c38307a23cc2804c1e103be063c0c5829e9ed710547b5500789b61554802c4371dc93ffe08b8fbd03c2077c7978fff0365400e1f883fd0a194006119829e9fff3cbc044836104ba0a7c03180ac9ffb048c0de4ffb809210541c0847907be0e6a7f4c1171fd13fe61b68fea9fef082c7d44ff58e9e1d8c03980a302023fce0c181b49fd701747f54ff1841602427f5c05f053d3fa67f480e49ebb021c20e8f5c8f831f0441287591fd53fbe34b8fed8b0617ba7f5c20b01293fa6011807a9fcf0e447f2c8150bd13f8e043841d02ea011404c4fdf877201047ef84469fc300e47f047538f5e1d4a7f0cfdf01093a0e20a80871d053f7e3f08fdd8eae023a7edc3bf088d02161e084468107020c00b80849fb3103c2b384549faf1a8c27e481f80ae3d323d0c2910c72207c3d04fd58cca1b3a7e9c2b301c53f4623084e89f9f13743234f8b9f1610ac71247a585221eec3d24779906a1de27e6c381081a0e6a7e5c74f0eaf20d43ab4dd3870a102a6e6cdcd0d36374a7e4c0391f591fe63fc881b0f853f1e26d850c9f8b) (ReplayFast.packedGroup 6 0x48a608f84cca44f015c1de8072a44b00bc00e80e888df117423752238fca111278ccf19011d488630f844a8f43006c368476180aa10a48118761240515d62ba87a0a43f019c21c83aea39f10b48e7521d8c32112a90dc3d1073148661e38444a42f10cc22847978f2e09ea907c429241d485616d89b4a42701241d05211885a46aa907c3c5088d48362148444a41706148115209829e023a903c435015d48160be80e6a3ff193433951ed8a5a3a561a686e2951731342c38c5694f310740bf809e8883269422089a294ef0154837807494eb29d48ff91ec94eb3a548f78be494df29d4545865514dd29d632d865314e929b65358a6d040e2f52536c20914d729ac53f8a7505b229e2535ca6b14ee0b945364a6b85be0bc453547f18a3a1fc28f9c0dd23e5480e1e3803d00e5479e02080909e4b10a40524b6b80aa3c940524b6996d2479c5b5520182ee1afc28751ff842247ba004ce4f1ca610bc00451fd8efa1f928fdc7570fc2111a8fcc587078a0e428fbc7770259437602090dca3eb03e401a51f38cde0a1a8f8c2131a9147be6aa820d1ac947b68ed8bd48e9303dc01a46398e9218e28f5c51b1c8547a621480a6a3cf0f241e18dda96d30f141df83cb16d1479617d82e31579478e2148446a3c33c7422351df80860e3a8eec1dd16a5476e108820f179147660208f03071d475e2128446a3ab015403a5011807a404239fc3790e7d45b61e3916c9e0b393478251d38c3a20828e8c01b002e03fa8e7c42b190d0eae24e83ab0999473630b84489deb015477a51cb830614ca8e4c04500f9471e0a891911cc613ea8e2c7e10f7e42628e1c4d1084e1f527fec3731ff9470625183aea37f1d643ab8e7d0fc20e3c222846b0a7a143a28ac0590751143e28783f50a2946f60e991bb869208e28dcc413013146de0228608a36b10d422851b382fe085404e51b1803602628d7c36904e146b60af86d0a35701641d351a989ca064429951a780920f4c41940d5a05a035417284fea0e3134c83847ad8f5a1ff28d2c57106d606f28d1c7810ff946860cd81baa33f04641b681bca33b0e3c8cdc7f909f5428608b804706c20da41b690311fd602ec8505199831a02ba8cbcf170891465613e80e2a327173c0fe5191807e0544047518f80ae0e9a8c6cf1d071d462e0a591898082023a884d0670725415600b802309c205a409e86d1013e14441a283071efd3e5e02290551f2d182620f91088c0318041fb8608a30f074c2cf51858396078a344c4e502751a1e34386890815460e2c9858f21db013c1e890eca3030cdc36a517f832e02ca8bec3b9088945ee20e81750a1945e6207856908a945de34182c6a2eb019c21c80b09de7194c15482f11de512ae03083af095601f28b9c32f06ad45c61968356a2df103480d40d9863603621aac64d0dea0d543394a4b826a3ee2523d16f1496291c2d48a44a2df45bc2e185b715d945be57a85ad15e11ed638082ab0ce61ed41ab516d9cd2407c73e83e70fc6111a8b5c617010945a621484470ece02928b3c6850dc14596208844e9eeb13447ba512b830a135489580a2a2c73f3c357850aa2c31d9c72b515f8a7e110a8aed1410109456e1a686e4a29b158c89e4f2d82b645322f5c50d0a2a133c34b8743102217aa75cc3ff1e5a3ae4298510ba21640aa8acc1990375455e0af915589c214321aac7b506a9454e238847b219145468a18444a29f05d486c4115824a045414f514d832206d2837d06f0e9904a63c487570b9e082c3ea8093012204a400281fca29705640c8902aa29306340da50c589ca43128a3c43b033202ba3f4c37304e91d9e3b387e8a28b1d0c3ef51438ea61fa289fc5cf0c1e015c21288210fc21f7c3f18f0d0f921d442f49131a2620ea2411c425227e208a89ec6bb0a1544ee21280392276432c89e51418f9a1f8a89ec0570e9e1f2c89e513f80ae023c3aa87590f921d4489ec3a90b66207a724ce49012144ee01c882122733c5c048513789a61f5289ac03f012144ce01d91318b5a3972897ce530f1d002e00591189fcf0de42c386111fcd44b601180809cbf08142168e5ea2571d9c3ee51298cda0a0a893c5cf0c22407a892c6970c0d0b4634582d0a247047c7de51118b9e1f743c0878d222139ae1028e6aa2431d4c03a5047840a411a888d1110259447e2e78205209e17a288ec059085a028a88dcead098d440e2409102a233173c10281f8a22f173c0fc50e3827a438c09c4ec38d2e3b0a88ac3d9106710e403083b110660eba889c06107060f644065111801e07e2887c41d02d20262886c5110a1a199c3438646868f1a441a386dea2170d1409e509980864262884c2190135441e2c4858b0c8d441623c910387a20e6a08ec05b20023bf408e8fbca1f701241c0841720360e6c2c4908321f639427bec4db0836153c286851108f611c435790c91ef944062e785ec9cd7173c7355001815e400405850ffa19e025287ec54f0a1940061a49000a1f7139c20550f9845202c287bc0bd027943d63a78757205143ce105875f01213b1e3ac8e7d1cd11eae3d586388fdb135409644d98ac6142a26bc4d709b211bc3ebc7ed0fad1fc622e848d08de3b1c3f850f1882e41e2877c04f21db105c240839a9d33011c74c50eb80d60a7a874c0bd008e11f408f80e4a1cf0eec86f4e558146395404750e58836))) (q (q (ReplayFast.packedGroup 6 0x40d2962c41f26394ae619792c48a2b10b428a433386664ae2900c56b240146ce20e91b2a597104c04e5177866645da881c04f220540b60a3902c9fcb3f941c841ef861a07ba91cc30f259548ae0269238a3e7106491542b5856a47ca06cc66901b14d0e1ff8604a6834d04223520f8c3a483a9a0cf1d072143a60b290e8a67f158422b533d89c2057c28844ed89da179a293c4d10a4d3ed60c1856f1f694cee1b381bca67319b42c65337808e045c7d95335831e0d840dc533388620f5c7c353318aee38da997c56502460fa274cc3d91d31435e02090d72321478630791e0a62310a4988481ba4d2206c8c44efb86f23bea996c045012d14e60268538a657012c0b68096a0370f4c80d516f87ba45ba994c05724054c9e21283c124b94c96207856123694c8e270816b0a254c8678e844285930574164818f026d044e990807d022601fa990c05f00ba048477e8082a63f0644272815d02714c7610d809aa6370f74206907ea63313448e35261881e4982975c41125d54c5e77c90389fd3011c7f4531588620eba989c0451dd3016c77453118c1e111a987c21f1cf14c3602e92370995002e3ef8e530fc21e24116800b10694c2e09c930987fa02ba983cfa90fc139862088e609feb01547fa5305a07e111a981c4270a7e1112980c2031ce14bfe108881c9ef70e147bd52fd807a082c7638090a2430f2489052fb8b5a4972890c1dd224239a2892c4fd0b9a449297cc3cb139d4bde1ed8e3ca5eb019c40652f380723f247e59256a5af0dec268842b0e8540ee27380b320764b5a842c04f2109452e272914aa5e313840af900ca5df394c41a52ed89a213fa911c4fb084e1e2c91152eb8c4a114a974c04907a60e6a882c41522094b9e3de87c71cfa394c3a987e3014a01d41248446a2ab10748aa51ab877a46aa972c04d08f248e2971c49709894b8621780a2813f012c04f5121a2421f1a96fc43308a94b762b784569e030de478050af8c1e2082183c307215d4b6e20f809ea5b346e421a904ca5af02f409b52d58dc62ccc1a083229e53147407940dd8cde037479451ff855e47fa0f3c06d03cd4b4e07d819e9d4703bc1548ea322e14b462b78454a59f12ec07152cd81e20422648cc9102962e8213cc65504f14b2e1588ed6a59305dc95d523f8c9e48fa963c681058d4b1637792c38cfa1b5a1a1c34305a93bd677a902883f720fc36a41f78f0e393c0fd81f707da003c09847b58c961ed2960c6ad0e694afe1a59166a57b144c2c1846b07254aee35f8510a5731a0c36b50f58072015487a8074a56f0acc74f52b58b064372959c61d088d3ade15b828483df19bc0708eb6802b07bc0f88014a12f080c84b501d8b9e3cfa42fc86110be00d27a2c18d02b6407404c80231e894ac61ea84569cdf094c7378094905b011c41652af8db6066c29b52ad8cbe3b320e7c1cf03c54aae1169160a4ef011493b5161a2c22082954c251054e094a953c20d02aa024a85bd0b70fc14a06214805503ba4a02952c6c30c8d4a8e2a29272a41710bc90552a1845a44be41a912f04a14a7e1e58446a53b104c74042ff86a20bfa941c05707824a0a94dc43900ce39fc1d781830916149a94cc41320fd4a0e9418084a52b10ec94a52978e5206f294ac1991ed14a4e1168250a0b710dc82d5233892e48ca948c48b076949ee269927a9f4b3e9427e528f8a2612c428847a18f423d72917cfe103860154051803900e603bc19a922ea28b4514221506fa0de01ca6e7c0550072111c3f087df0fc61d5c72987512052028c0398141030604040db4bf797ee081c6e7528d88620f5c945c0610761497e218925ea513040429e81baa50f0f2c942c42900aa111c941d14300e94a061e5844722863d3293fc05b1c893d3e0228e4687d73cbc05642ff8d3e0bfa1f4c3691e9d00461f4801107d649ec162877f0e8207f293ec173042a025a93dc2c5029a04c20c5c41d02d2436a060c0c1031604e293cc2b3050149de0b98096a4eb398c0495273a32e4642938c1a51cfd49be29f8427089149b6024839ea26300f43f087df0fc61efc3e4875122620e428e5c42d23953ede2b78fb6a3c30f148f091f887df173c10482c507de1e8c3be87410262003c8c95217883e086c04e507f8aae485a255c3e1008a10c4255907ea0bf011420c905ea4d700f41e3838ea4d301041c751cb8f92394c02c91ab0146122c8e55267881e15842275265846a08cc08a8f2f0375498e20d84070be6144a930c4310ac2497e1ea8450a4bb015c1d4525b840608b473852598aa2114292bc2110121206e0a0881aa4ab39a42c3925480c702bc0dd806300ca3d0292ac7c5102e179a929c56d08ad494631e8488a49f1e54779524d8ade1142925c18d1cfd41fe20983d708a11ff627e907f0ff949261fa8450901b0e0c1e8880ca37b39fc0588497237a0ed2923c067248b0e0c40652438d7a1802920c4db229b106c8a6513d833239fa755c61d1ce10a3620d913c821f0a8c75540f381e6390a083c10f051a041a91fc2a50ce5454620990daa1d700e48a8406980d243aa91ec66324770adc141523988320e6a8aac16922a948de2188433093948d630591faa467136c21b8530a4630f1c02a84290eaa1d647298751014a028c03a920301de0cd40e1922f855a3962916c149001148ae02683a0a2a30154214915100e5) (ReplayFast.packedGroup 6 0x36ec0c1818d204a34429a4c0410b0e4d2239fc0b527aa36f42f5820b016a4f546d78dbd0e7e17aa9f2c5710e6d4f8e1b5815d036d4f862b2847d0a1d4f7e0b8850ea7bb046c2b281710a1e06dc91c80e69e7f054434d8f3e903f0ef440f53d9862606da9ebcd35204a386a9eac5eb27aa08441c485910b0e023411089a6a7ab02d46c4473f8b0e0eec39f51d18776381a24cc49923a102d61e280b4a76715940da5329841645b205ac5eb016a475e7fb8d54a27344e48eb40b58bd64bfc05a52c182ee143a85ac36b258102d699485eb216a18741018067276620cc1148427016a38b29e6d0b7088d4ece7388b86a6534ca42f580410b9e082c9b753299aaa17ac97f85eb216a0f640469328a16b17ac0208d7f084a42d29d7c7e125654ea62138e2ca6df183c780534780824782994c2210406268a985c041216b42d4948cf17256541962699064a347019c21c83b11edf45d40e991ba9e8b3dbc7a245eb8bd6362a05ac43b033202d22f5c3c50bd51fee7b991a320e118be3fd85ee8bd74ebc2f58d57224e18bc6e450f78a7e1fe684c87f91ee53d7e24581830a4d18be30e8f5f002e451c6cb862f21ed3dbe00b801b031a056c985462f9ebe005c8a38d97084e111c3f087bf24d611ac3f1875120d615940ba9003043e143c05780b124020c4c0cb862f037a08e44e78101095e074c1da93289ebf3d7c7b7861d21ef109c22387df0fb238a429f90f700ce4a4287bd0f71c2d4a4621c8e7f22ea46ec0c181d32522149a7b7c03d1c5a18740cc913d0ab6451c9ac93a900a6019411c8447067a1f8c0dd87511edd3f962e78fe49ee7134c236814709f52cfe2b88f728bd74ebc2f58b45275e17ac6e490d1008a3f8c77483d9167d4c5e2c889da967f4ecc30783791b864f5c6e345eb8bd64d1c59f80371fcf173c1028fe6967f4dbc30b83791e8a3d7c9e68b3f262e2e145bfc42727a92cfe30b8b7f1ea22cfa9e6d13d16ed4dbe86880451fc63d1477483d90f5e185c1bc936f27ae383a9b7d3dd1c154d1e5a980451dd20f6470b45eb9b3a4f7c30b842527b2006c00b8037228e2d442e785eb169e4d1c8af45eb840a10742b28175279a185c1bc85cf0bd611ac59d838f26de1ef29ecc617084a0de47af93d9170a4f5c5c153d986f210ec0cc855b228e4d64029806504720d2c29a85370916133c1d38fa90f952cfe1bc93d9167d4f7e0228f451fc6434430b842506f24f7c9eb8d3d0c2e10941bc93d989aa4f629efce2727bb4f6c2698d40a7b70de49ecc587223d4ebe9d78bc6a7af13449ead30722bd4f4e21384d1260e4c0a9e8d307088d457e213915ea79f0de47d4423d8e2e08f29e6c18d23594f2e3df838ca7934c8484c436782de0d9c13e81bd0962039a9d7cbd50b0e0e242c88617275d4f1e40985eea78b161c4d353c39dae039a9e0c33d047120561c888150bd94efe34b850ea08f0de42e79046a77b0d04371516d8c1e45b29dcc03d23c14ca69948d7e89af135c64d50f7884a4ee27c4c5cf1f111f5e22e87d708dd05860b090f6a77710948f053b980ae4ee2290c5210fa94ee68988084a76f060c3bb53b5902e17ba3c3c811000a1e1c88c53b3884a109c6d953b18b9e4b5a733c5cf1ccd4ebe31689daa75b010c8f053ab8b0e17ba9d4c4251c2d4e9e022841d21b6026c0bf821e822305e404b40bb808e044405d80e4a74b058c09e53a389a605341f74e6b902639aa9d0c52f0e694e7e1e48b5c9cb7081472d539b878a4e6a9ced10d081546ee73f91bb22e92dce1dd83c916e54e6e1dd8bfca7334e5c28686c31f9d4e5e288850f08f63f3a947c3fd07e24a3a9cace6301294e4e1038b66a7230e0c1f18858a71f0da4193538d87ea101c3025089a112400614e806520014e2e11a80b2a713019c73f819320014e1e0c6813aa70b4e140a481551a794e1668f814b1bb1498e20d860124c6181a8cdc46d233642629c1c3d926f941b60c684e102be1b4409d802326f241b29c0cd410a86351a9bfc0951df20e3a9bec12326ed4dee1038d66a6f308d40cb80aca6ef01dc041531789a613445a04777a1321ddc8384fbda62e4262419c0410e9344e4223411d80ee45d411a84391f7a047203bd175046a39fc21c805b03c21d2403b83b1075e03ec720474983c245d411a82331cfe10e41c1805b10664d341da85950e91430620d90c0a6eb106c2ff84070a154d0e1f89342a6e7015c8985371884e4dbe26a8742a48f0edc1dd83c9248e2dca97dc7590ea21d543e4842b25f6207a69bc4d309a234da9b6c3b9088d3dfe7bf813ca5670f14959536b8772475a9b4c54308894d9e0af818d0da2008c0575365876e4d8e2b791b4a6c31d5c9afc7e124dd4d763c58f74a6b7465c047535988760664059535787e20ffc303535587fa04e29a9c31f26a3057416a534f8c7619042c950879e5e421a9a6c0fb053d4d2e20d86c502ee3c7a9a4c3bb07211d2602d80891dfa01dc3a44fbd82223ef29a2c43526894d1e96b87de9e3b0e4478e9302a68b0f84975512b885e44aa1aac2ab06a941960219064a0af081482b52d59d924b5282ac41d20a9435626a90d4904700e44114e5f80b2397a8d5c42d23554a0630e9280a55f157c957401180260042904c0432411449e10291269edb084c7b651f1842247c289dc3c322754c7615f9184a1570de485550358086)) (q (ReplayFast.packedGroup 6 0x64c2b2841b02464e0c02d937921a2456404493750d82498c0de82730a0608cc055941503c20faa931c56506da068c750850d098e137424e5129829e050c68f450787e2141c846428d8c460dcc1464a83824615c482045018836142c36085fb0c46048c02d937922b2022428080ab04be2a0c00f8eb08a0314041354edb8c46048c9c190d100b60db41308267016202b49ab81930352068c7509003098e127431f8eda87d73ac413a801f07d509ce139850183c2077c766934d098d0a362b881bd2122060428084b70519324e6c980d31a112de61b9856b03792be6649814902aa326a283c5ff04b206cc0dd850703012b1e362841b158d2bde02087570f7e023c1c8838f0282498a563d323096205aa543d1291dae1802541c41b081617cc84543eb8836102c2fa908a86ab016c8ac937907d641440f081df16f2097c12e812300fa006c86882431e5e49942b886e306aa03fc77e4355840e12a424f8d8b06aa28fe30c8da086ab28fc5728af7158e2be4196835487d74df402d915920a207840ef81eb07d6097c12b8a85150616bc2d38a8715025034956416b8d8a05aa359c6b32549110622089a8a32f465c048528984164a22932c25d24c94bae09f8180a3a30f148e85159a5d60edc1e29158a5d70edc1f4843525d64df41dd8d7ea86f11dc05f80e49dab106c76a53058ec61d9472987bf0ea21f7c9828390825705bc36293e0801f04ac097800f07da07f2a1accb11f7a364218bc31701d14c5623884689d5f103c270847d1d5d4a261038d649ee73fdc6ce4f2382de3c8a069d0990f861e2c3b4846d0eee02e47b981832512034a1ebc06107ae4c52a19c391071e498e2c1846b24c545f6212917ca86315bc730542f840e3292a16c6bb0ad64dd2a15c2071ad150a613690e5852a439295ac41b0c024e3495a8510a84f032c1c7542582960022a11c06107b20204a10cecd099929f62188a7ca7e310cc2a893f0a1cb0a4c1204e59855a01547f080a303863962719c41b21ca144c3578e32a1fb136c0b890fca72b01040aa9395283d1db60b78369037911be23780f10ed9507e34f8f74a5c7156c971541d8d7615ac39b5243842e490a772c55708623b9272cc0ef066a39623b6c76d0211506e8898d7ea56b050495a4fc78aa23f1aa0cc0bd02b2038a791c3691e4509be02a91d50852478c05281d904dd40ae11481d904d93a660308e9882c7058c81553c583064472923c3e120fd36f63138fd894fb0f5422743e987d23fdc1db8dbd14fa2de602d9379015a064c77e905094fb0fa46de91751fee0edc53e83c516e6494c5bc4dbd87d23fdc1db9247046a08cc6de812320a215c482081e10156421a6dec3e91fee0edc923937d14fa36f25bcc3c907762de2923cff7076e17641c48591248e161c105856f08ae096c4d3524787d208d41198ff714fa50641b983c5248e2dcc2b88e7f03260a7c33b9091041617641c4859104b64f12a0ccb57078e3632a0bc15d036550560c9829ea82705540a48d34a82313a4205540fa6ce0fc4836540d86e615c4932427186e6189c138540787aa0ec28acd37d23a144269ac82350ab6451c032843b022a421c1b691589df31fd47ba4ec38a86110a1f4cec3280e3fdc1db856f08ae182c53e820b07d2161c8848dbd19ee0f2480a8b8a9d87501c7fb8a7d07d238ac9308dbc9c9340e477c9034951f06448024a7da80e3fdc1db856f08ae182c1058e491fee0edc10594070ade115c2ec83890b22182c0208ec3024641441328269037a050404a875d102e161c53e8a8f0e0e17ba761cff7076e082ca03856f1d860f245c14ec388ae182c020840f1f0e0ff4a068141012a1d743ac88171cfa161c1c98ec30bdd392634d8e48a81b0ff49fe86971c9339249d5535d9eb605549ae875aa81710bc3a1540984c606f2733c8171ccd501e8798d8aa76b4ed43ae5405804a007403e54038f1613faa00c06107654ffe32186c68d871acc3618fcf0c8e11c424a900308d2008c1d74f238ade3c8a9fec569081e1442837c05520dd4fee26884f8a7f330fc0a18c2ea7ef159496053f587da13e29f9ccb31f7a364a9e1c11b02e211f49e193e09eff006c7bf53f189b6472a5bec14f01290fa61b98b7d1fee0edc92993f10426161c1e28d5f0ae2048c0de904107d205bc0ae8183195636148328d00a7e33fdc5be93f1076e494c1b980410b0e0f141dd8571024606f48208141012a1d6473e8d79024601041c9846b098a020c0f081df222640546c38cab269a43540c78d00a7e33fdc1db9253078a31427f2c5871fc94fbe214874896fb43cc7fb83b70792494c5be4e4980823922034c0692489494e3139252a7db010421491e0a3f311ac90050f3808247e487987c6a3f301048fc509d81221d743aa87411ca6427488b53eb88d646368c684469d1b045c74653e9a2b606da9f3c14b21e907de162814903ee424a40dc7570f7e206a9eac3fb07e61152884c04102a211b4824910920714e7e2858ee188f63b82884c3ed0eb61e2c3ac8e7d2211422e020850b0a2211ac0a0937e82d713840b585109b7b0eec70c4dbb8286023a40ecf1720511cfe0ec908a8bd70b140fb417d82fa143a05ac5eb016a4f546de820b0e7e02d49ea8dbd0bd636ec65d8067103a0edc416939e9b771cfc05a93d51b7a17ac21c8067103a0edc9cf92451ec6) (ReplayFast.packedGroup 6 0x15c41b846eb8da61baa7c9c41b1f253dfe8d98f7e9b7700fc6dd53dd88fa4f725b9c3c516e5442e2aa946c8cb702f4885427b8cb609ea92cc40f24b1490e3119242a7c305c49f0513f879644fa93fc23724fd51f61e48f72a8f70f2485554798ade497aa3bc055202151d60ad9044a8e7187493954718c3a49ba411c3c110454c2602d818d261242c2a37c04f023612047d9546d89b645eaa35c11b00963ecaa34c51d1ac5483e907805508524bbe97787de815308b4217818520ae44443b1800d0151519e2ae92dea167418c818437186e242ca68cd14b1a314f961b993e4a8cb1d543ac87c91cfa14542d38390a27301041dc9138a8c70edc82854618246428a8a1c5b3264d4386223914321c14c461e59310a8bf10a49dc545d88ae17e471e545b87fe17faa2cc6210ada459279cc34f1e7141560279054a49b1034926530184524c02a2bc3db25c9513e21a9366a6e70ef49b950a38092428a069c04301a5418e00d90629ccb05447329038a3e30d2c36f51efa3e247ba9a6c33d069206ea58ccb1716262b7658b8b188dd71bac5898b1726991bae37886f90dd62b72a24c349047d2c663828b18962f1c2c37a8b16a69b1bc43748ad8962f1c0458b47d186924d3212fc7d1105d08de09183e10ade020ca278297057e1334265845f246e3e1c228840d046e434402d882d093a0ec4244863d230d08de2b783e10246020c22b825f0396512411b435580820d5404a5081808242041c9545587761ddaa29cbcb28a3161c5ea544f82460f84041856f230a115aa24c33d06923eda8c2c25f2309443620f9322a0ab0f6ca2440c38706021c0b484e10ac2030c2059055221a15ec1d8524d87b64932a26c18520e2393488e544b80ea3964870544989023f32a23c06b1ec1511627081650a19510e0e98f609f2b139c7ca4eff807e3bfa7c9c6bb1f2551067478171270248e49f0543fa3e614e42fe8512a87b15dc1d8509d842208b484e543b8b061802853c381002e00848534a79843629e287dc08b21f550e600b806b1ce60e72a1ac5f908a50dbe0bc836ea4b310cc92c5417901a005c88251c188d62fb608d92e2976b052c8144b05807202522bec1d10afa169213dc2a3019e09ea567c149029e3092566cacf176a2b3437c8b04976b1bdc3878ade959f1c2c38486f1159d2e8e5f68ba3028e2ed2231c5d30b0104ce25b91c081ef03dc09980d708c544c602b8425078e44c4959541581620d24057540d82da436a9c4c43927114fce0a5808ea5bf104c96f533588ce03e40624f7f82d2138420e85651eba144499a8f7ea577158c95d52e1883a15848aec43508a93eae02a92e08f1b0fd496847818f021e347d54ff1a2ba4c9a094c7571fe2001c09453b780ce10e41d8538182e2046c9c0412d8ef204b29d2c4191d014e0e2148fe0a70311f407352c18d8a4b029bec41f1d014dde0b99216a6eb01dc05a534588324c8e0ad90daa62b17142df93ee9d5743e475552db8a7e4c62955c22d136146fe02090dd012205048df4845884a2114952ce530fbe4aca932c03b24c718740ee9282936b26d44dd82e5138d456630e92aaa2a70f147b95129841641b601c83cb0c1e1d2280cc3b91ee53ffe02691049e3300fc78c4fbd84364b6a7cac0bd05964e927b0c57b0b3d030e24a80c29e5f0d8c84841118096044276dd1c30fc2457a061c0c3262914ee29b849f0a750d561aa87589a57158c35d841b26ea454c2ff416b883605aa68ec58326e9324e96b8de6822701241ef8ee880ef01dc02d937902252a1e7fd8d9280ef01dc6ba480583064092089c04907be044a360c7811009141e8128d2a8243082c5e540ab8c861b2203bc077024202aa088c21502210486023912302da3e5c12b8096815702ac5eb407781562f5c03b8a871b1501de03b80ab17ae141c6ce8cb30242173c021936e824301140ff8209012e026c6b383f1083a059c7b08d93276e342203bc121076e3e5403b86c123a104860558c9324fe08cc11a83bb02422f32649c3b701564df49cd4a87808a016c7a7915124fe406412b81a100f51b067a7825724fd09761e283bb1c090486090825c8a0f02ac281d1b717ad14065d78bc30eee305a1aace7d072509761ec9376823b109c60e40ab815649fc80c82350326047477e9122823b09742808355015649fc11a823322b2048408e45018156016c28083e1105914061aa91591fee0974a1a43eb828634721aad3450155097605583e1264902ae8ac8ff70156367208ecff700824a246588d9106d2054413980d31a0d02ae6c580ab023a05bc7ff411d815604741c4912303c243443dd8117278609741aa850126f60faa280c18d02b206ca1f5d0d122b201049c280950eae1f846d093691b310d5689181df03c23cbc541425da246078402d811706e609741318269016202b48469343150e068c9a7907701cd02ae091915901560da49978273196601046c98151192502ae9bd80aa851b3ef465540ab9b1632cc8ac80ab265e4fca139c18d282d02ae8ac805b0156063405783f120da4fca055d1591f7a048c1aa805b26f24344020808d051a44a404a87591cfa0e442c18d930aca02ac05780ad03760ffc1308506815745647de8041225202543ac8e7d0722364c2b2838f08d6160c3ab87e121a24e0c3dd81830156182c76d84430a024e0426788248157)))) (q (q (q (ReplayFast.packedGroup 6 0x52f6268940a8f470de43d154bb886a3d74a45906b2973005c12d80b0a28700f402b914300e918be34d862f291950b61ef81958ab60652911c53f09a2488a973c7e526054a1e26887fca39714fc93950b18d764ad40ff91d9285a46fa81dc055085200f41e392e695f342c40c6815907fa40ea3b3d11d0ece42ba38dc71b0dbd28ee3408af894673c149054a3183ba4a1a50fd20b030a135405c812d825a1d8a50ec3b90f7a39f48e587e30a7a45f24c4c1dd131128665188a1d143e1bcc50c4a31946628ec37d8a3094671bd43868a32a38f154c8e354b78a7e294aa5ad1c5256552ce7d38442a95f0f1497f400b8c3a10a40058446a643160c84f521d840e1d227e1c5cf04123f0a3f7c5452439193630793211cd109de196879504ed03ce32680f30fde19ca95cc2bb0cf13e0e28d92b9295e124213bc65505e209da753c27b1d4e043a247c65d063a17f47c1858c88b71dac3b88e910f9e123c1e6845b07121222a58c0f1021952be3f98842a95b1c5c18783749d6f198c75b51f5826a3c4a754c663056e0a1a07ec0fd23e90c26187872506e9042e078845d019e123c754810a85a30c2416854aba4523b2430254a9800a025290bc17f242d529e2148b9aa85b11ac2c1942c903b207494f54a58b5e21b258cc46b1df52b863758b1915c1528e1e893b69c7338e47ad54a18dda2982a4fc3d5276d3f2e01c80911f96207aa4ec3c725093c3e72d8f0f1069526e43994998dea21ba9a1c3cb268543e687c8250a92f16a4437499389120eaa4c8c997132616a44c853bf82e64112897c429225d4036267900ca68700e43a449bf93720b644df50e1902647327cdc75d1b9a205c23593bf0bdd1b86297834d01f61b84321849c866b0cd4077879e9e0f0f1c5024f0393aa275c37489d89dcf18949a18e609d2f08141058bda9b9b0104781839298330e141c083f30a2212225dfc6951ef52ede374899a97632f441018d50974b0d043704b69813e14e42c84aeb88762c1a528cbb717ea051c5d24a2194a22882573cb7316d12b8e0a38bb294af081474b4a5194a213dc2798aea94a32b9c27a8ae2949b1cbc3194a0588524382501c20b1b2128065028a0309ea13c45004a0594a2295c2798a04940729345014ba384063a5a5cfc1850ff52c462088ee696172c2c0a5814717612c2e60c814319d92c261f984050c0d0e8620b83a0960f01940574833878e20ca57cc3311e0d2bd628f833925852bce7cd8548914b22944318034913b227444f803495e3016c0564aed9a9208146b24a5f8dfe1bb451d483d9aca08045f24803907a0cca2d8c8030b61297629f9484949b293427b8a5694b70fc41fa8536948f2efc6b14a439ad2358c2a18d5e83ef081c0fb479d82360fae3ce8a4315f205441f54a438f3a2e8a079c52301e5288e5118dcd1ac9288e34f869d1be128865108a2509e2288a2d9cae90b66290a516c381142317dc2c648039006284457a85bb15e528a61048be88f3b28a43ce8b9f029a2eaa3cec1450f3928a60a78af88b971ba452c45b9948e16e42d585c50b82297a2dcc5cb0b6a16e452e45cb94b6172c58445b1945216c458385c7161116c62da85b1161528a65788aed0b5e2bba508c5bd0b822c42506ca110b5228324ffc4f709ea24a24fec33b059d27ee4fd89fd1452148c51949fd8a3e147451649fb93fa27ec28d89fea40f0194903549580ca08cc05654939b5a185c6f541cd895e0ec424e41c9839a0722917c03d085e43d4855808f0eb21d443aa8e53245d52460a88822a2bf3c2c29850b382460f7c041501380c2048c8094fd389a214fc77e45db8106418c7e990b289f3134429f846d21321ef43e18e7d25ae1e2c3f184f90bb6457aa47c12300c20f648e4548d8d363dd29f8c3bd27e13b1e76393f2a91710d48bc525d80ea49742d98084a91316cc72e547f89c251fa867c03d219e3d6aa43c4351cc15216214800b2399520e21487bd1cfa394c3e487e3223a484428e84448f471e8c8a28743102e1ef42f384f1071907260e48034a4531a3436e51c78836136c35d92410a2211ac0a08efa94fb188453e50a7886e20341e890a700d63d8482d4ff9890248a277ec46d238d08fe0e5823e8db7051c06944998ad61aec2874195a0a212640cd81951df91266828812303763fe41b0807d09323bf21a4c6db069214daa40cd5103ba2d3aa08cd5b058a33f2744c63b1d1113a6322864109d115fe01981bf0c8a19042bf9410a8ff0e0c218840a813f05e404f512180aa206601e91208f031e0440c5437a23a1d9c8be50fd88fa43f27eec0391fba14528b7c41725d1446e75684cca18705640da4e8f82e23a3a05dd38108fa05c42b280bb286e127488d4e8f82364e049f085651d1e06d418782b1162f0cfc1ba43dd87ba2c5c8b74e4da18639349054a8f82a23c62272c55b09ca2a3a360d0710d82149a983d307215d519620683db20fd483602a83c708521ef43e38e7d1ca61d4c3f180a3240648340c181010a7a06d29d9c12327654c7604794651fbd4c362c38354962f01247e684730ade048c926808321464ab4986409f883e086c04f47d18a6614d427191f084af095c98e435d83961f421acc35d05160d623d9c2a10f6645ca589c6eb16262c5c56d4bc9a5122f22839c06107a60124839807f094a4cc4a00546d80920f4c030808086e3) (ReplayFast.packedGroup 6 0x51446bf90971aa9034e091856f07c2020c0548e7708ae07349738feb214647240dd82690bb2295c06941cd8ade0f8422b8123010602a40dd82691cee12aa069c56f024602a40da814107c2115c04181bb04d239dc93f92e71fd647242ec85910442269c2c38a8b28a6352c84b8d6a815315bc1f0845721c2048c041927f030602a41eb84c50f86132c784846b0cc21c84396862124a606f40a08283249208dc06981e30532017c0cf91c902be057409a822714ae07345f7930d092508de1f081230ade020c78492530f86418c2008381009207240f140d387c2048c041856f0152115c78483d703d6188422c940501a608dc2c8858081a7048c2b783e10106115c05490e101a60a0e219915e81a715bc1f084570246020c0548f090c4235cc1eb84cb0e5a06f40a0817302ee05740b780d30082494c262846b03060c1404a87591cfa49a41dd876e81a7034c60142378ade0f8422b8123010602a41eb8f0903d6494c31084cb0e5a1c8426286611e161f0c22c90e1087e01b46b281cd1f6e066c34a86471ca211c423a858d050a08dc4dc828305b20a8455f8ac3157a27cca5883a501e2116a141cad3159216ac56a4237846e0a0c16f8aaf155a16ac5584283954a2a8c5508aa713e22aac55483a501e23e0a11bc2e505e22aec55c8ab70a3638b20e6c1bd1fd60a0c8e4822723ea29b2054c1830ade0f8422b812301f602a431f863d246e3e1c2288b1108260cdc11b8221051612740c8852f0c5619d4266866f0cce120c39a81a306d629d46b283eb039a284c1728a068517048c1f08083015218f4145433787c2048c04181950516127211bc56f07c2048c0418457015218fc07d9237162218f47788237066e1274297862b0cea42d219bc0fb0ade0f84091808324fe4a348898e4125a60ae40ae81bc846f02a409183e1010618f411b828b9c6e4a3211bc56f01f602a431f923716220f84091808308ae49342c884510826088452b8f870c7a12742d081910c5619d4266848307d606045068a0a815303ec0c1856f07c2115c30590e1024649fc1ee862124a608dc33b84a30e421cb40de81410516210c19b80a9011a136424e86431496166c11191ef074e124c02080951cce1d72249c141092605641428a6b0f0a318484b8dca892737841bd8493101227ac2168c6e9013369c84b8c6a874f0e9c6b9459b80923f3226cc12307c2020c255d28d1c6e166c0f143a7808235940468123037a050407d848b093a190c525822323de29ac04a8eb70eaa20b43e48053074e385a054c8430ade0f8422b83dd0c4203ec92982370cee128c390872d0516438419b80a9043e3d3c60f4337881e1362054c12307c2418c0548047247a03a2054c1230ade06f41f08083050a02a409a818f02b639047f5822314ea4a348518a6d179a2fa42c88336815305040c1856f07c2115c305927f03023d3c255841320be07fc22884230152349c69e85cf0b0e412464f40a993da173c0548ddf1bba319c4048da28153299c7058c731b6213540544a67a05e3e824f6c9ed14ce134c1bd83ef222235241168c6494cf0eec67580431fce370a4f6c37b1be627ae26983ef222235241168c6090870a2c091856f07ba0f8422b82370e5a06f433b925301f6020c93f815d1da2067a404c4d301511ece02080950eb239f49a4476f8ede34c21d3d1cf07760e9a3b7ce11204a3362249cd0d212e30ea19bc3bb0b0e2a02182c1230ade06f40a08183060a2f3419b80d3982a35cc5e080d317590cde74b820517c22ecc0698ba0860b082c6b98203197a370468a94551b69034e1dd80d28517048c2b783dd07c2115c11b872d037a1c6439084a30cee494c31086e708b24384a028083087e01b428b931b08664a64889925903224abc24981eb1fd616444168581050e060432382d70cf61a54182828b06672e8c52b8bd4851729bc4d783330a962024403876f107e1b5c145828f065e04344f5433393da29c453d8a89019e1eca11bc3e107ba494c2b784570c421b9c07d90e10246020c8318237080210fc03684cd08be48dc9268f8708a24ccc24483f3082612740638047105a145c0c892af0a5e07247f58f4106e21cd40b782d1044e3a1c33d8a75108626bc36b8333066e299a421c84110861dbc40581070a9627b21eec0fb0ade0f8422b812301060f7476684cd08be48dc5889333093a06543155333a666405424452e78ade438414c829b03762cfc1a08f0925ce18fc22f9420a5cf127491b85369e13131478484ca9f6f0cec1a28fb6a4930a740f150e187fa4922834c54521c241a2400c80125cd53260cc81b6a487160c9215361a6c202428cbc429232d531e23c93f6a98b10a49e654c388524632372c6e50e694e662138543216f495c78b91cc9d4b42dc22445a38b463a940ea8e44a677421c08a933a8d674e5c9cc84710d65050e0a18d08a73b3f3c9ce54c182a2050c6814a098fc207fc57b49f9a7d64fda3e1c2bd057e132a3c2c31f14d6352218bc31701c91da61dd8fe68bcf1aa435a8f7a8a331f0c3c587c5102e054c35184ff07da179a06ac0b909a611b484c87bd0f86393c3b4878b01a907364fc8f13141103d607a81cc858f1f843ef87d51ca61464051418986620b1c0c487850f511ed619587b4a97f10341cc52c989b64b22137ce7d0fc61f1c3a987bd1ca609ba9b7c3c526dd)) (q (ReplayFast.packedGroup 6 0xe1c1c181ad097a043c0ff82f514ea2c2425981c31d5a168426082fb0bca359418f82770716097449a8557166509de46e88af122e239444181c7054203bc13b42fb9256238445a895111d6222419581c705420bde77980ef0f29070e0d6810f03fe2fdc53a8b0905ea12f41a7895b07e6007c013838309823ab42598081038617946b2831f05ee0e2c5b9893520fe2cca17bc8bf157a29c20e1c92b116a222447580ef1d4d06b65fb8da10e0a0e1c1c28aa911c622dc259832b125e06b44a992ad0cbe231c2608e9b054e070c123888d11ee0b7c2c08352835b3684382895b071612f448e410f821e2fdc4ad8033003e009c01884bd035a225c44f82f7114a0e2c25988a085ef17e42cd4285916a0e2c45841ad97ee12f400f8027035a01f44ad838310b215bc5b9427985520e1c1c18581050a070c43385a11099043e0878141003e00c413c82f71d5a4b3a17bc279018e0bdc6d08701070e0e144b3896b090612d424f8e9b111e24f447c82a901e204243b587a714762b8c45c42798282007c0188eb4821f05046d087070e021c141a7895b08060fcc1bb838315a6043c483896712d614b413c8513126213dc3298abd19aa24141dd859912c2113466e84a7084a135c49e91450cfe1f5a13ccda10e02259c2b28e3f093e23bc25a893d111e03c417d410f84f22b4c7568141121a256c1c1879b097a043c1dd83c9078a2e9c59a915119a51e6e0a08b11121a27fc656427995a60504588890d1c8232b2087c2f71b421c1c48988e5121e130415082790952220c3cd89110e8e043a720c14112b60e0c4ff84f7029624d425e852d121e0eec64b4ad395a63ab45fb4e3f87020e14337848895a705046d0870715a6243414c84c11c7723a4068892895a71c041a7896711de03240688ad3096a24c214cc29911ce03244424ddf925e0344476490d89662fa2485cb6b121a242c37689009a7b4b3c0754d318cba2ae2588c40307e6144425985128a5b100c018813d0a5a04e24b5cb110e021bd44b54ce78b9e413c7c44cc9a63e2cca64dc8ad01a222c260cc38707024ce25fbcda10e0221ba2cdc3870702166a5f4c4030cc23062556cda1003e00c407180eb036212ec5564bcd87e6007c04d48bd91b222f42e188d28a5b14b45994bc1803e00c407184b501d504860908d7288a70fcc1fd93d5097a114a5dec5b710cd29461f5884894532fdc1058a289193232449185c512ad20264048a50940f3ac45034bad8cce12225d1c387070638ea5b5cb6b12d61bec4a64b6b8e0e1bbc4a74ad59c7e0c824b3cad512ce1c344a64b1192d21bbc4b34ae39b422b5438086ef23da25a256ac7010e0e252a569c88f0e022202564c44d0c612b0e14a8e7a957f219c55ec3870706167255dc387070625442d088c495731a147bd4ab79da621ba558c8710dd221ba2dbc5b7109929d61c3838114e92a9e261807a92bb10141f98ea10cf2197c2ff4905920a25724b1cd6d077e35aa4adc3811ae924164ad87011209258647e89210e02248a483caa712c625843808906955b2ab44a5894d0dfa2522557c403006206849754aad955a258c3848966955b1c0c37f89609557046c0744aa995521be4382896a955325943778962954f2a9c48586fd12112a9e385870512cd2a96212937326d92a8621680d295130b1400745b78b6e21ba540c03916d529d632f859294e316b448b4a6f8412367a536c2db05b2232a535c5c910dd299e01e903b0722185c2d68ff0949743d47ee85ad21b9284e1dc842d00824c72506c3bb01a9282e1c08383140f2b9c9c849f382e646e206ac14501a927c673184fe81ab010c06a463f882a11e490d40ab8c7e02aa344c15d03221a224f6c7630f7e0e4a4afc4110c42257a4f5c46d28ed26e629f8d62934f077487a495f8ae6457248fc4271d852466213936890c733942a08cde908733b42a18ce6906b18646ac4809a9823bb466440858796450c0424469802e006c24a846907fa0eba3f9cdad045a31ba18bc0e9062e48f23d4c8630f5216f42dd891e8f5324642e0895e8f0b10bc26890588f073c343fb85450d364fd482e476f8bf61c8436647458d0a197438986c8851f146c41f8e9125860a3c8f5471ba9822b8c5f046358a1241da2edc0cf066d169634586ce8b37197c2c6433d867e0cf4059458181de0cb43cf457d8c961bfc33942fb8546032432a82fb0e8914be39292b8821f03c408744d98bfa3f52255c5091d0d0b4609a834505a1124e18c8ed88923011c2ed44758572098c1ba445b89b6144222cc4790a1d10068fd809287bb0abc37980f1259a1dac3ba8e911062123431a867282af4b1c0ab87830f510f5e33092b885230a443f98490874f326c0a18bbc8313049c0c44337854609e2182c4f719350a6606880cb10f90a2e38d863b25710a160e3833485070ac41858374846f074c14f41f9882e0e6a0e6c57d0b4a0e1c01a416582ca3aba069c211045a42742e78005000207e472588348153034c091856f07c2020c0548e7708ae07349738feb239206ec1348283046e2e8c5ea428382460f84041856f015239dc22b81bb04d207349738feb03c60a7485181b508222c44310907f1e120dd424e8311062a18fc322859326ad08de09183e1010615bc0548e7708ae06ec13481cd25ce3fac06990a3239206d40a0927f0b2235cc11089a71516) (ReplayFast.packedGroup 6 0xc4437885710be214442382ab0f6a15f416b82f1105e214c3a382b30502031c083435f80de1c641c383830b420d4e43388590b6a21ba19bc32507f6009c05881cb1f8221ca198c71f10e50cb60e5944881d703ac1c2838301f612742ac93a0864b0e0c1c383250b42219c438806f065221b4195c5af0b4e21bc53a886486530fcc1c0801f0706188c3138265109e026c090859123a221947b99452864b21c4037830d10de01fc505862708a501fe00f802700fd0c363388387070616745de407f954e01fa184c56d27a90c162038eb8860300f4913428f8dda0a3a17ec17725750bee1a094ac856f0adc18442f98aa64b2217bc3df1ff10ba62088a7c83531be40d442a780820e42150c6ed15e90a662189406852310d48cc428b881e3f1a142c65d0a5d08f61a0823c80df1a5c03740c387aa030a141c3cb260909ee01e923083af0ff43c641c5807e3cfa0e0c3c325f506c61ef90fa835b10947ef41a98c162b720d3c415287d0626a2e8e788273046c1b3410f870e0e0c2d0410b92b603fe43288590716216a037c06f01d7043c42b406f8312100c1f980eb096606bc289810b01fe01bc43940ff86be0b5c0d78031096606c420181a902720aec01384a901fe0a7c0e08ec110aa3ab4018801f01ca100c09c81a7115a21f444c88e7024e032c18241a78062007c07283f30132100c09c81a7053206b427b888511620a8c077833706621e520d6c3a7024e212a0d3c8a1112a21d419882a301de1e542ed410b835e00c400f81b101ca0fcc04c8403035204e429e83eb04ed03ae0c4806f08060e141fd838301d60a6c1a0833f0676042c1af894f11f622ec29b8663093a23cc4a082e528d103ae075818905760dd4133801f0062075c0d68311050634f418880eb003e069c7de89f30c65069e188818917d200c41818403027a29d413382d701d6256c019801f004e08842ec81c5034e2264452889b1142195434084f107161a9c44e883b09861e642ed8874834f07fc30583f307f60e0c27a83a704f611441428143053230245ff81a70772326c09388f4850b33545d5913919b909ee26182991959099e20183f31ded06b60c480eb179a29d4584895b004e0fec0d681410356068c186816f015e0ccc46888cb11a621e4455865501de099c46780cf09e20e2c1c18bd1008202543aa87c90fe230c49088cd484cf0e041c28661091106b6037818901d629d458481ad1d5a0c920d6cbcd00620ccc46d8cc90359075e07581d7179a3684133840507e61814199426791a21c0c46b41d781d6062415d837508060fcc18882830a222ab45f482bb12b6368495c895d0cbe075c38188a71bbe254c4ff858719d1075e4a488a31c76250c4ff85e119d103ae6d0806f01d6075c1b0828b0311075e4b28703129d03ae1b4836103120aec037840307e600cc00f8027006229d4133826104d22c245e6923d01d609ec0d18285157a3e2c0eb813f053e03fc25180e90a160602142c8db11e60be45e4427b88060fcc00f80310a2240c413d8f8b11b622a417e8bc884f7100c018813d04f60a12075c18914ea0da4133923d179a2c241b081a70356062420183f3003e00c409c81b50a220b3425d827b01d60a165e483eb112d09ee13d889705d6233213dc2fd05d2226a0c4c10f10ae368443786ff00de00cc00f80270062217c6d086ff04ee05042018031035206c409c884b10e6211c0c481ad10a90626077868105d6062428b93bc84ef07140d78848838b00cc00f80270062217a0e1c33b05620c041ba41ad86823b02037cda100de2ac2085c40508060cec5df406f80de042c26184bd096e2244256894d1d5a24cc49f88f10a3603c406782a30e96390a085ca7500de06b4491406f94ea070c3698da10dda07144a184b304f6130453a88eb097a12cc00f803101d212cc4958889019e0a8c48a895b095224e40378abb074a0f24085406f8702007c013838303b2020403741c58cfa3684376895b0ca209dc26184bd096e221c2568ead125224dc0e288e884ef368437681c304ee0a1414883d712510a4625983870706171446085a10b5624b2142c9130966243a13bc67d1b421bb44ad838b04ee244a13dc4050806007c01884c10cc63dec34a8301035e039475b427792b60e2c32884c11d5a12a444188e51222071622e85850c7209ea0e1c6d3021e256c6d0890b096623fc53a84bd12060e2c47e410f92b636841a7810f0da61bbc485896b097a12cc53a892312660e2c4ab410f821e21c20d6c95712b60edc1c589330cc23b34464410f9b421c1c5fb810f035a2dac8f8863b1d9a070a0d6c10f17ee256c2598a75097a2e8c0e384a9069647c48f686e30c7619ec348851709823b340d68285065a09dc460892d110a07144934277871623144a888891272071615381c501e20e9414841ad917e243c48a8883122223d448b82a7038a194c078845d065215d2087cbf712b6043c0d684b323da12f453a81c7924a25641c58934835b3684383895b070e0e0c5b588df0dc20cac49b81c3255a3ab476685a1128623a43308945054224a40e3838b1226130c44380f1249d043e5fb8da10e0e043c46f88b3035a070e0e18a751285070e4618abd0b5a25120d6c32b1b421c1c4ad838707064ab47568ecd0b42250c4748661128a0a8449481c70716244c26182f7110d043e5fb834f12b6))) (q (q (ReplayFast.packedGroup 6 0xc4557813f01f6131a134c01f00622aaa075cda100de1c843338269018e03aa167c387145903ae43780eb10a50ae60378079063a3312070c0e104d10ade1978827107e043c36b40ef805a0adc42b80ef10c10ade037865d05490abe18e8ebc854b07bc430424d909e0934436429b9a92213c16d8854851f010480e4079805a01e40de4109805a215a03cc079006600c400f802710be04240f78da100de09de1c383850d5907be016885700de1bec09ecab910e50426016885700de1ae432e8da101df1c34437407980de100c01890e300f1037605a8bf280f31e74424402d821201e40378033003e009c018885b04ee00b406e8ec505620bec42380c710e603bc15b837510de1ca4395886d10be043c1ee885d0942171c42c40ef821201bc01682b105f621cc762827700f2216c06e80ef10920fcc00f809908060e141fd838305360cfc32d853b036a212c24e8505027a2172016c27700de01e442d866701de212408483f3003e02642028387006600b401383fb0062214c0f7850510be0a94147833b1ba6215411182e315da213a152c0330062007c013806f00f2216c077866703de141442f84eb10a61b9c38b8873021e2bcc157428f84ee01bc03c885b0cce04246d0837505762ae443786f310e509de037807910b6199c08483f3003e03bc04c830f0626213c0f786c5066507be1c0801f070a00c4765848882130dcc03781ef0cce2ae4439828f10c203bc0378381070a07bc2828667091248e45e040db81b604220f7c07910b50426333826881df0a940d181ab00de0c540a0807910b609dc423884b10da07bc333826901de214c06382a302121dd441882af0dce1bdc31a868510e50abe0378da1247e1c9443742a5834606bc0378315028201e420183fb0e52216c13b884b0c6a07bc284868b0d0a214c75e885510e614dc427851f1d9d09a61c083850a12122203cc06f047a01e209ac65d10dd01e609a8da100de21cc03c886d0de209a203cc06f070e0e0403c8665142101e62358135051e2184150886f00f2170c43242a192b629d425e80fe851f368403786f304d30a14437413580f201bc394872514d621b2087c2a1051d01e6235806f109a08f4087887310ce01e443682690e4a04d2134c06f1b421bc455b407980de08f443982690e52405c03c8da112b621bc07f86f31592218203fd37b17ad01e62fb862a80df01e400f80271d6201fc1c3838310e201bc50586210b3a219c03c884d0b5a16dc2cd88648543145c28d80fb10b90a7602090fe81d7193c075407f90da0a7403f886e853b01e42e4884c851f147c425407f90e201e4037830900fe282a133d1ef17a908fe05a8de8827b148c523407980f2043c436832b10cd04d62d7886e80f321c4037828f0ada01e2075c2a50f2e48fa03cc3f3051e0fec228832501d601e40f240eb864a0a3c1f983fb08a203ac15c840300de1c7c09e853704ce0d9401380af047e18843968387070616841c081350b220b5209ac2af00de10fc37382a10269099e1c28383053904f6075806f06d6099c09e871f080a100c34a83f3070e007c1c2803103460264288864721a6294207dc385070603ec24e413d880600c409f81a30279099e03780eb06d60d941678325051e01bc07582b904ce1c7c39683f307f611443108387070616841c083850c76163417a832d053a0b52196c40307f6064429b42f580de03ac1b2836b05990a7624e829d1dc50b5649d893d0b5224e2133c06f051e1884075872d055e0d941928f9904cd0abe1c383810c92192c328858d12a9099e037828f01d61c7c21f872d04ce0a8615088930a36221a150c2a100de1b9c0f48827105e20fc40582af129e237c33e9180855f01bc373851b0a3a153445d84f5034622a2150c9690a36252a133c3fb004e02c403780eb0e3e1cb4147843f0dce0e1c1c185a1064a04d643781351116224c1968886826b03c409a81e9855e19ca09ac827105e20fc748880b091a152c31b894f2302237a075c06f051e10fc1c38325070a009c0dd81350e6a0d340758517228e1b640c8823f0c8e192416a806f0dce0a8417a886f0ce620bc405854b10c103ae192828f087e01bc09a8735037603ac42e8621070e0e04847915b0c7619ec2c681e905420bd4133864b0ca2255217ac2af05522422133c2a100de1b9c133867310dd099e07881bb01d601bc37383250702007c1c28829105e1ffc3a3880b0212031c263848909d63d74133854d0d4a088c48082f511a10a86440888f10fe21ec16f87b483d3072c7e04135851e01bc192840508060e1c1c28719026a1a5479b4135837606f41a28135057e0fcc1fd845108060f8425681e90a620a741ae428f80de1b9c019801f004e00c419886d305420d4c2b88735096e12b442f885b10ba146c147435d804e0fec14f819f039602c2147c4f1051e201c2a4435387020e0c42c8337a3a2258a150c06f070e0e0c2d0872d06a601bc397872d05720cc433e86e707060e04019801f004e00c41f1835f00da21bc42f8847055e15f4413882f107e1d1c1509181109621441ae94b110b90cb603786e7070e0e041968841105648fc2d4887d111219b42c9432d8cfa01bc37382a110ee4604196887a866301bc198833686bf0e041c1807907c50cde19b887300de0e041c187190e3a3b7c1af83e300f201b4019801f004e) (ReplayFast.packedGroup 6 0x355c7aa861d13b50d9e1af841f28190d86307835d8b0e0e34786835c86bf4df421f83a306be0c546c8435f82da4df421f838907460f8c212835f02220c544bb8d65029a341c5a9914b26e64c0c6cb435fa6fa109421f80b506be0d8455291310c1e317a1b0c43f016a0e241ac8b2f1cd64aca1afd37d06be2a94898860f1b910d7e212837b22b22d8c30790af0b0e1f8478687bf071a0d762e784ed1f510d6e02c843f07120e8c1f1859103ca2d4c5a2860f0b0e45a403c8aef148a091c2cb8633158a1cb42dc4359965602d45ac435389c60bba1a2c1ff0e7d0cfe6b393a31a110cee05a8df08663136c21d82ee865f1bbc4f0432d8d8a086c53c817f006e50ca195cc4d00ee352a194cd7126ea31520b3c21502ce4cb2192cc5726ea35ca18ac3890b0e16441f189cc861b006c89643098c3a01041e28748860f0f7c08f90631e8d007e00f939c81fb007c07e41c9803e072217dc01f21810bd600f868685df007c2054035803e00d2171c417073a268c2fc89ce8457016495041578f123c347c481291f52445c8c984ef0456055a16ac6170e910b4e36282d1884a0b440ff913923b23c6c8df860b08d614f468e42d195ee1f849b5917d0c1614f495a42cfa876437215cd24307210ade78290a883a3183c1df81d0854b185c15242b387721fe2155c46d00860f148c642a58b0e4f1c95942a182a6488a14dc69305a509e6268853f09f9004600893a284ef051450f42698d7e1162126c7df0fc61f243a89489264d092e29f8a8e83f71ef43e38e7d0f921d4c3f1808483df158c85841d582aa3f5a09ac4cd026a132a0e8c4470fc23c347e141c78cde0acc143413f880e4c8209ec185085e052c72a41358cd63eba087c46b24d9042e1e287ee82130c6490240ff937a25f417189b681f7007c0e881d5006901e62128079104103d632f847f24d903ce33b8fea81df47742c38b4881d710c420683cf075e50e41d640e187aa487a06dc1dd1aa5036601c8f11160902663f98e5680f345041d4406f807a3c1a019c4d116fd00c691e816f1d5100b602090cc804f0dac39d401f8062009c00f885b00de199c55c81090066526c6d0402789660a8200fc1090066368400f802714ea01e2013c031005a1134235810a803f11ac4ad801f0062009c260809901fd009e00f8031004e12a406c809908d60424019895b1b4221940e3838b0dea248206cc033006201bc1c283830d0a14aa04cc1090066368403cd49900de199409e4027803e11ac01882a10991007e01884bd097e01bc00f80270cca2192013c109005a00cc6d0806f070e0e0401386f514222552013c06f157201e44ac401f870e0e0400f802707060f8c03d85a1292e219a03cc02d059e01ba016c0331b4200b4037885710da01e43858d3110dd01e60198da1005a215c43686f910e500ce0198abf006201bc39394a4806700c4037872310dd00c601688570066007c013803110be01e403781ef0e1a04d203ccda100de01e435586b71ef501e6037801f07e601e404d8099063a00b42018033070a009c1fd80310706215c42f80db01d617ec3b782af10de1b9c38a80d910a6043c91f868b05a20c1c41384ab109614dc4288e9110b63ca413c885d108e12bc71a40d980f2036c075806f07e6007c04c809b055e1c54439802d10ae0c743b7886f0dce17ec0198031004e217c33480d901c21b3c423885b0cf60adc8ff40eb806600c400f802710be0fcc04d809900de4f54075885301b2124c03d8a0a81d700b442b886d0e1e3684037801f07e6026c04c831d01e603ac32e80ee81e701bc00f83f30136026418e80f505b203ec6af40ef805a215c0378387070a352432382d90d16215206dc02d10ae01bc00f83f300f2026c04c831d04861824077923d0d9a1d1432e88530dce21cc2d286cf065e215433d80da80f300b40378387070a01e4121885701de19741528da10e2621cc19786470d5a19ec345885501b648ec42940ef806600c400f802710be00b442b824300de21bc3868da101d6214c3348ab90e720ca418640eb805a215c43782ab0e1a01bc91f88310f720d6c3f5884b10aa0b4442482ef06b1036e3f581fb0f6101e6016885701de368406d93d500f201bc075831d01e635246af886d01f7185c2f38d6481e701bc03c80eb01de368406d80f30bce01bc18e885510da1a2c2d284d90cba21942dd886e81eb01bc42a886d060e092c42840f381de368403785e701b621b403780eb05b2214c2498c19109a16fc43240eb81de368406d806f070e0e1412686ad0bce03ac33485a5053503ae06d824d070a03bc6d0806f070e1ab46a485e714da03ac32e859b0b4a03cc46640eb849a0e140168da100de0e1c3568d490bce1ce455c866501d603cc46b85bb11a503ce176826711da178c47540eb91de0bb446c40db81de368403c806f070e0e0c3908715021203ac2d080fb005a01bc2018385004e0fec08782d1037614dc06d80f510de21cc425885b01e62172087c033003e009c018885f10de21cc42a810f10a6200c91f40fb80de0c6c76c40eb857203bc075806f0cd2368439082cf0bce04fa075c0ef05723684037872101f603ac33286b5027d03ce15580f2827f0ccc45e40fb84ee3682075c07901de03ac134801f1b4201bc38a87210702009c1c18181065a03ec2d28621140d03ee03c81810806)) (q (ReplayFast.packedGroup 6 0x42bc00a815b01de10949b9800b1946352c01d83588457076c6a8801501de328c6a58b45213213e49918d5307e20fd450e41db802a056c0ed8d5701de077430e82a1045614e20edc01501de45645b29323268a44341f883f503b50b8e1718d54854344c49328ca683b732f46e08dab2132520c50e8dc4810b11b4150401583b6021400a8425065a42bc9b98e8319f90cb60ed8085002a0cb47fd8b3a865b03bc2128c8f275a33f20edc1db010a00548a78d0683b702140ed8cf8810b021419f832d002a46cc20e8175084a0dec6b38145058a0fbc4b984cf1d163c5218ac5d906290cb600a8e8306590eb62b2933a86b314e40ff913e865b0cb419f81db010a352c01d93ba865b0cfc00a8fe303b6021421293ad16b1021600a8e83002a0e8c0ba8fe3087e0f8c1ee808507d60eb2042c0151fc6076c21f83f31a920214196835926ee36aa1acc17501de109455293730c1618648be8d590a7a1afc1b587370e763aa456a432da6ee0d62042c1db07e635240ed8d4b03b6355400a8fe303b64d2c19687bd0f8e39f4a4187c90ea61f8c0428b6087e70f7421f80151fc60e8c1f1817507d705144bb43dd83b600540778cb1229e328a1d6d1b3229e3592159c1dd1661076e00a842506f605d415981db201a0eb20edc2b303b60f7402b84250c2e111c3f187510bb2090c21f8cfd016a00f461c8a6700e90f760ed82b30bb200547f18243087e2cf405a800b164d076e159801509d603bc1ee926503b6329a1eec425056600540ba8fe3083a03bc1bd8617088e1f843df8f0d0fbe173c1d68f8926e2133c34b85131e3e2cdc23591df16dd0ace00a8e83056600547f18b3b2262349a159c0151d060aca1bbc145056d0ace00a8fe305660b8e6b9913116a50ace21f80151fc60e8c1f1824303ca3cec159801502ea10fc7f183a307c64ddc4bb8145168d0ace12180151fc6079421f83a307c603bc79d8b3083a305144be40159b260b8c00a82b306ee013493e84251a0e074467d4377809a49f4212837b09a60ddc6ce93a31f521f84981942d1ac50dde269842506f64c1c026927d01de35941628cb1205a2d4c01d837685670acc67e80150566134c212837b260e35ca00ac2e30566005484a8cfc802b0b8c84a82e3056610fc8db83a307c6086430489a3006e0f7405c84d3084a0dec5a4805706ee005481643dd81de329a1e7c11500c50b8e1718d5686ef015c212877b0efa1d443e687e524b90b8e15982e306ee0e2c67e437787160dec21284d3075a35ca171c61d06ee0acc1e783dd008a107c04d81ff05c50f7667e83cf23a61f843bc902d008a4b14a0843cfa4ca0f3c59d804d24ca474c3f0877901724b1493d8b46879f49945a443ad8c2e4f421bbc377056603bc1d683cf196e044c61443cf875a03bc1e78c95022630921e7d1d30fc203bc26983cf071610941bd8fa919990f3e30e804501de107c04d81ff194e0b8e1ef82e2875b03bc64780ef194603bc65393bf1662474c3f0877924c6000c93d8ca487534efc10f438ba77e4c3a1bbc0ef22b2328a1b3c24923a90ace159842501de0d9c9d68cac86cf0d9c15942a58d46083c1524367884a4ee421293ad01de0d9c1bb8c8e87072cc403b8c2686ef0dec0778425166201149d1927d19490d9e077837706ce323a1bbc5d9087e02d4613436789a603bc212805920b2328a159cd9305660cfc0fdc1fb21310cfe0778cb285670acc19f8b4f236e364215bc059056d0cfe159833f21321ef473e8e530fc645f4981853d0a8a0d9c1bb9109168646dc0918c451a8a4f148204377968246dc69f436781aa1b6c1b983691ad10cfe15980ef067e46dc658433f81de2cc2159c33f1aa2345c1b382b301aa1b6c2a28d4906d635621b3c0ef19450cfe1b3837721a20cfa1bbc43f06ce02d420f937701de109419f90db02820ddc64794b51a050dde2128377195a35846c782c509aa4acc8fe8f9c86ef32cc15980d513710cfe5a7843f016a4ddc077833e86cf0ddc4228b2918a630e4091855b01de0e0c61a877701aa0d9a1c1d37707060e1e06a8c4a870703bc613437781de21141bb8c811866321c62180d526ee358a1bbc0ef06ee310461291c526050dde0778c530a7e1fe46134367830635940b981b486bf07fc8b641db807a015c212861722d64a0c8c693410fbe1f8c0ed86570f921d448c7846f240503be0bd80ee845707fc212822a868b43f49ee8f2127850cfe5988b3b01aa2d1a0bcc15b218903be1df93a5067e03bc6f993a526fa04446b3842506bd03be19f817926fa4e940778d4b0c3a474c3f087e71e1a1e4c1b3804b02da448c7cb8345012d0d9e6368a8b1cb503be6a5843f07460f8c0f28591139a262c0ee80ee82f305e419f93a51add05e69be833f02f2012c212927d1d02359c20c835f83a235ca0bcd37d067e10948ac8d551a96183c8578419210a1f842c18f0d03a2173c6a485e902f207fc5b4433f9b260d7c1b3833f06ee04442128383070b07446b34383887e4dd462b4377867e0d7c1b3816d265a07fc212843f26ea0e242c8832518922a2c85782a512f61f8427b93ca867f0d7c1b3837702da503408b83f5067e14f41c0d0a103790cfe088842506f650dc0c18d9d207a0cfa1bbc36706be05b408b842506ee14f40da81830ece44749528d5486ef0e242c8843f286e060c0da81b3149a) (ReplayFast.packedGroup 6 0x18ce020937e8bdf260452f897885db120c07342e185da0b8490a42ed93660bb44dd45e99386271437889c88b93019c2e493b685bf26d44df82df05e226ca2f3c48d1abd17962f28c0902a62ea22f2c155029e33722f1c1a304e91236a09848d18111136604844d181517865668b0315fe1bd4565424b884e092a0d4c6eb15c22c4c0d486fd15bd176e1d885c989420ed22e3c3c516b1170e1e8921e8b7f0d348b345bb8792475216cc99d133e0b644d04283807a0a0a2dcc3510a863d622dbc61d146116be02a80a30306401a2d6c429261516860f281dd079616821acc7df06b24a122d4c055078e00e486793152175169e4e986fd13a916960a584d314c916861e8898a8b3b054ca0f44b589a6053425a459b829a00222ccc4270611165e213930a8b2740545d0457f9ff62ffa015c02b0afd16361038d5c8b0b048c1ef84f92166428c02f805d03c612743e1457d89a2150477e457598f239246174559994608346524553878a42ac613454d82a213d22a4cbb1061114ee6b891cb194d14de10683088a5f3544296c20d1ac114ae30e88348a43054c27a45139a9a08346ae421d843a1802284c53f09a23e9c93745059b664b6c65c413182621f8227ec427085231d227cc04907be11cc0fc44f58a8213448cd44ef82464692276c4d102a652ca271c4d523ed136636294c689af4d4c9c744c1882e0a24337858b242512fe0a18acf185512d634f8fa50957151430c844289534f5c66e44a788da30ba249c03f19550ade15b80090006424a246c14d17750bfea0f87ad05fd12160a18149193111be01f8b7c88bb15949f09381023611f435d911a86ef159420d847d27c24e0408d8ed50d5e1aec26e8ead099a0ddc1f14459817a0564818445382e6357a226c5411821111675684c888170eec85544058c8618ec2444403863a4f620f8c1f11635100627482ee87f732c43bb8d0687e702fc88343ef87d62d3209bc023026d0fae0ee8d4e83e307745e341318ef21d5c0a584d3226e4fcc04981f1000604c20abc14b1675024630c942a800b08443ab8091000a1e247868f8923260bac0ab43dd8f564b1a08fc481023e039a1c2c15502a2052c6b18d1919810d4e28e89ca859714fc9fd413b82ba0b2c09d41cd8baa0d4a07dc0fb0399058e30e89d2802b058c00a8bd684d3442460e424d8c3a2f9a0d6c4171f19058e0b18823035a0934a48814b196651bc684424d835a058c1268417104605046c9847904d232cc79884850b1616247e7850d094e38ca134c82325e2050a126c1ad02c6208c0a0913b049a183c30c8d911b3e158c1349288849b06b40b18823227600e402b83bf084a4a7c3ef87e30f921d448c780730916280c0a084790202159422c84c7050a06f20d6c163035a5244411814b077e10946ba8cb31a124dcc8a581eda60636620d6c16300720efc21281ad03da182c30c824d088a14f41c24345883611f4a228344870b35d46c990b11b4107b60b18aa51ae906b60d6860f203235ca0d6c16322760054552812082c72d541c281ad07ba0f7c02483f307d60f7403b8385035a10941bd83ef10421f843ef87571ca646441fd8c571962458488e907903060fd4944816303da44dc68343fb84160fae1ee81ad00920f7c1c283bf07d60fbc1f9d0ef03f211ac65992db032a36621f7c60f1b390fae82889a304ca273a1eec385035a0efc212843f16aa355c1ef861d23a61f843ab8f0d232232cc24090ef24da18b46ce858315ca08442f784f708010e160d68a8716a90b4e2b88ffc85a3047c1b5816f1e4d06b66ba8b55024606b430e86191aae368403b857106e631640de8141142506b61df82d11b2642ac6598425008206b48c6814b08d60e12168c425268e367402083bf05a60b446b386bb1b4218640d6918d029e05242358cb3070b4cdc6844377a20e4212096c12d22390cee2a1833a86bb02e41bb435b842e46ba1acce531cb10d1e99b8cf885a70ee4169433f8aca272a19dc56513a50cb605a8c5685c7470c9af42d582d63522115cc6d21a237da0d3c155283d043e1b5821c81df15148e687e120d21e0c2c1810e80f3084416a401581de01e40b483bf002903be0778079083a436c0d3843f1efe00541e08e9c834f01e402683bf221e0052077c3bf01dd059e3f08f0d1f1103be03c8fe3002a3d14077816700f20054115915902d213847c98d59034e354c0b484e11f2610742aa8f1f22164d2c0c886af02760d1c4fe8535094a06da0d3c1a722b2028403c801509c21074043843f0746145c2a1843d05de1734171917d1b590b8e02c842506f61f843ef8e530f92028c2909210854307745aa41a78456005403c816909c211e40d3422b80f23f8c11580ef05c508ae03c801505420d6c5a48169201d07ee19d8c8280f30efc03c41db89a214fc7d2926e80f301e400a8f4518b1059e6268c4922622ca2077d475002901e602c801501de056c0ed90d9208a164403c81fb045636446798f55170e25ec0b381531ac908ae0ad904521b235ca0fdcd91196207ec6b94079802a056c82290d90b2203bc3078079045600540ad904501de10941968cad275a35ba196d0af0fc21efc3078015084a0dec1ae9045084a2d240b38384845742bc3f18751084a10fc1d1806d26e60f8c65391331399076e00a81db05420cb4115934516890cb600581da8543))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69e19d82e101a21a5c30081a701f6159400a84270a86180c6c085e921da1564939852e8677034434b8601034e03ec36286b107e6166c0ae81a903ca26544be82a129022f9c0a88cbe85c318042a189d2835313e488381ac81a3150c30089d301a203ec37381a905c218e20d4c4b3097a48aa068c0fb0a86180406889d3035207fc31a40d181a2180419d40d18dce0342300c1a70dce1a02170d3bd05c1069e30c854313a618040ff861901f642540d386358aca180e21385430c06305c5f7869f0bd1180e00a84490fc21d5c89a8cb321da3602300c0fb034e425430c81a88bd3005460b8bef180a076c0a985cda1da2eba0d4c07f1351069e30c84270a8603ec84a8bd701f61b9c0d486b1034e0fcc65992731b250fce20b804f090205bc08d80e507e640da2cdc58d03b6364a2c6c58d0d222eba2c6c143182e051c5e144f7840e2a2226bc3c515d10f5e91486dd0d1e0bba17fc41b0082479c8c481ff028218049c692bc801f052410382c503ee0254114875d0eaa2bc43a08e4f0306003a07dc0fb1b310a4e69b84d51a6907461ec91a281f7362c14980fb09ae187c21385431aea0f5c17f8d6717ae3d149be81751a12074465942ff8a86109c30f83d71b26359c5eb8f451a120b140a6820105fd135e1498543084e187c6ba937717ae0f5e0208ea485270a4c6c542cb878e3c6a149c0fb05960a4c6ba8d57084e150c8a78bd701f601dc5aa83c726f63c6a149cd751aae0f5c5eb807726fa0a4c86c43d780ee109c2a183d717062d9c9c9939487af0f1c00a92191e361f843ab9029270a492c2c642cb9aea355c9bb86e7042e0da41ad82750ee60f1448c87e10f7e2f5c37382a70b06193c30040fb9b1636641eb80fb059631647f18d57084e150c6ba8b55078e0154977922085970f5c07d8c591aae187c6ba8d9306f249bc17187e10fbe17343fb87bf09ae359c34f859b283e0b2c684815308d651ac65944d7883e086c04f86031966160c81a43d79b3203ec2a18d5717ae35d462c861f0082080c8cb432f802a40546db40fb81f6107c8a790d91d02056c1eb8d871ada36142a0832e87af03ec20f90d91d0246dc8a783d688972e147138cf11a820f1c06a43d79aea3664149c1411b262d5465983c709e903ee5eb8d8b01f635d46cc85430082069c30c8c5926f6465a0d3c41b0d8a05dc10b938d1e2903ee07d81a7181d03ee0d38d87034e0f5c1498d5f01f636121ebc1a71ad90b9e6c0901519650a4e37382e6834f1b9c149861905ce069c1e2844b0fc21d5c5eb937b23cd069e1498f3508921f843fb8d5b1ae235bc0d38bca865f361c6288d851a022e7c655432789a63992173c0d11d920da42f48369042e1a4c06842938a8615146c740d185264ef406881a90d020b9c193863901ea4ae2193c1e507de2652173d3bd0d02005431c8681082e4ae41eb858b073212f41e8856d13a50a4e06881a905c21a0433582e68353105c10b83690c0252ac302858b0352175433c8ead0526135a068c65301a20b849de86810c71034619786530cd63ab4193868105ce277c4db83d70622048c07389d112fa13dc0688cac8a57387c2368ce2864f3ab4300934f0cbe19e495c8293063e4d44193432f8ca6079435282e1277a0cbc31a864907de520429589df0d0e13dc4e846a583ca19ac352868105ce277c343899513a20c44a4084f712f91a96300865f25721a041734653842e0da4300934f0dba06a432f86528b832a1454b85c11535178656685e10d4a1c3437d8b148d4b17845668adb0de62b5a340c52b0d011a5657f85b515f91a4e76994291d411a46675814b193d1a1e4ef89e10dd21bb44ee84b313a51a0630d8dbe85e30bc44ef466b8dc61b74149863b0cf1198e1f8945a85e3270c17889b6865f06bc19746558caa198c0a18cd48adb19ac70085411c050d061a0916688cf006c23344fd884a13f207ac3df01e90ba62b682e882fb11f40be42c7885e0b1a33fc41b1ba5030e21880c28cfb0f0c525467b8bb2295a326c3c90c9919ce3738a228b030aa42c0467189fa380c2178c708cdf382c696800918e519b638786f71391198e32a814b0286325a2d8c66302aa19b207dc207272903e63d484cb0b6203e407d466d829a2ee2335c5450a86382a331cbeb1a36052c6ea466197d637546e590ab1985197629f94728cb7048c2654657952a29ec3778a928cab2ffc5d38147177114166d78bdd0a0a36c2264c4c90ca916666038d590406166232acd4904062faa264c201040e2f72230c68f0c8e119423084c888cf119c07e45999c12301c6f18e150b323562329d2b9255a09d207ec0fd09390b8617086530e0a1c2c4f14653938a1bf44e3465194c21bb437f8a628c9f3b4c2f4464b9bca15046f343a78c9615142a183a71d66210a325cb0b178a050c6504649930225fc37e897c8b4f07744ca432f8b4e0cba31cc9dd13c21ba44ef45a78b4e278437689de8b4f1c2437b89e489af0da426b432f8b4e275a179c42700aa0a0c90542e793860cbc4ef42db85b618e417982e7137518e64cf82dd13410b6e4b9897105b625d22f4c5e90c721c2c37c89e48bcb17946af463993ba1bd44f042e193be277438089c285b30b8416c42eb80821ff2172c2e523ca2a8c1758ab285cb289450b82e5142918de0da8b17037918d64cc8bb7132d172e53085cb14a9) (ReplayFast.packedGroup 6 0x1f643f0853f084e1e242688fa90026446411483d905450aa60038401000200146b7806d0c2e109c29f84d124de49cc3f087df194e35dc3ab87d9022e4a9c1548d5a800f100430b8001000e02d4a578449163e2e5c1e3800a889314fc21389d30ae21934592400788020004002800717ea076e30b926f0fc2134421381da800f000420080050422185c213800726862db2200c0051ada0fbe30884868763161c1bc8c0909a22e54217911e8753134410891e70eb61e2c3aa837905ae502c2cd83a582a2435c236906685af161c2ba40f19bca2dec8908c78800b03c400282d7072b00546bf42d785ae180c16b804d220a0e521cbc1e523ba294a1cac00501e2000430e83d1072a4be45c443958ae207948ee8a530a7e364216bc2d71ff603c430e800507290d3639c9091069a06da16bc2d701e200140008c1f1b221874268853f084e112493987e10fbe1d5c3ec92a71aca01b40918d9f055315c41b58acb13ea3a8c08382a90a521d1c3db9172867315c46cf42d781e200141cb8339000a03c416b8397000218746b2842708921f843f387570f260e9460a8b81041a3d6a1d2c067087235949538b2103ba20f487c439f87a215c457442d7872e03c400282d70673187419c857113a50e560f291dd13290ce66108b892502322a16bc0f10c3a03c40008427072e11243ef87d90fce1e4c3f08789000a0f4416b8005000203c4213839485af487c24582d709a20a8c293852504520ce41018c1e86730ce412992a922e21ec441f86d50d0617421cbc0f1000a0004213853f072b30545c080390c3a0f2c9e642e3802a185c2e7948505c631ca122c69515d101e60ba853903fe0edc1cb8447102601e2002c38b000901e68f98fef0a1d001e30b84270a7e134493790b70fc2001c7d4404f802a15fa002c00101e2013c03c800502263fec00a8bff14ba2e4a03cd1a7000a01b430b8427024601e48e687df1ca60e5410791db17b209145c64395a34e185c1108a910ae252145ce4079800a14fc03c43178cee4242122c36b0ae22b2c4fa82451d4647a203ccffb182d00161088617084e001484d81131ff60054213853f01a631ca002d1cd216e1f84003803f0eae0014049404f809e01e45ec42b383ca265203cc04f01e200045ab842700720f2c03c42a3a43e3d7c7ed41f1872a3d84200918683b721ac7d4404f81e2000415181e50ae2185c00a804f08f2480411391db1f0a2902027c0150c2e109c02783b7088e1f843ab81db04223d6c5a541db83ca2ffc0f894b6809f185c15983a50422013c08d8481021a13147d9802f03b605bc7a442a3800203c41e88571054611e4900822723b61102151c6170ae20f4415982110546013c08d9103090213341f8839f20660ec4011831713510a8e30b857105460ace0f281f11492294c29f83cb163d0a8e0f28617054652044ca42a3884e14fc93982b314a5076e30b8427002a0a8c00a853f24de16c44a387e103b60b8c3ab85df0d46024c5f543a58c2e109c00a82a3002a185c213853f15d20f2c58e927316690a8e5ba8bff04224d0a12fc56b02ee0dac01390bd240103c60788d8883d3080c949400d89a2173c3c2800d281507568478320839f10bc1fc40f18c2203c40e7845303ca0fbc1d48a40839f03c41f781e50a5e12f2078c61101e103d60aa927503a9009e2b586bf004d03c602483df024603c4043948f20be4724859940508e6017c07e90a508c2132a078c0f1039e018407a83df0a5e07a480d83f1026608842e041e98a5e0f7c2bb9401094608845428a990b6a2a6a0e7c205009203c403083a307be048c07a848100da0e24830901b07e204cc040822114e62a5c54289ef153619641e6825f03d103e65ca8bfd00b2129460440f180023fec07a846b09021564239812307be012429780f104422a5c54280f90b8a16ac5208a990f86073a07cc4a3093a017407c40f18a5e043407a80f120c1043611088d481e315dc2bc80011ff611ac240855908e6048c1ef804900da0e2407e865b1d5208845468a8513de29cc54c80f105460e9408683cd0f9e1dc22acc53d0ae230442ac8e2081eb012480980f4894b1e145ca43f98c0230221cdc59b175103d679583df00920e6c1fc812308c2131426680f50b1e19142bc80fc88c315c46c641358872019c90f93b70266127c252857708c204d2301c41925d241cc80d445383fe083c22985388c03034c63c459b838e30ba2acd31919c90ad633880d2838f10bc0694081856a071c040446784422a12017c02f08cd14be1088bce8a3311b428c90988003354c0008d870c3a156225ec221148100066c38015000214bc2cd84bc8a5f00046c38601183637dc30e852e8c03361c000859b8c2e0fce2c8859b13b500066c38001291e12ca000c0491b0e00541f98e111836469c30e8c8720f60764101822d04a244bc3c88001219517a621480d287e7185c024811318aa0fcc83d82210cf63bbc1168a688b37161c6b8455983ca265406d8b508a5f02d41e28041298a321a243c587262d11de1e891750c7e39d49db43f3885200541f9401f890e11dc00f44bda91e3842259c0151af9118617a849f0e621a3423082ee87e7034c60043a1844226a219dc04104224ed492b42e18422173c7c4822d0f0e3cf20d3cd8b01a3034407d82e1034e0cec2fe8e78867701341d084b11c79)) (q (ReplayFast.packedGroup 6 0x2f0c02184d5028a0e443de8e4f1f21067e2b887bb078a42c2002c4bd000a04fe00a8c04800b1eec00a8079026a0014042ce1323a2336c0428dd6826b01e42d880bfa522462203cc5371ba900660008d8d024601e400c80bd883615c417e836b02ee137c9f4941c803301e46b68dbf1abe303c2b8841b0d764cf49f08123090a083405e83b71a5600642c1805b06aa518c235850b099a0ff49c68257016100661dd8018817b1aec20d908b027e0a7203cc571024601e405f819f06d61af439d87370cea19dc05e8da517e6379c6918cc7052606ec0c18203104902f60f580bd026907ae9cd8c0917761b6c5d440bd8246067c847817f028202f409181bb0306064c8ad8643093a122426283b703d6080c25441eba156338a05ec0bd003331c400c8e02817b02f41dd81ff059d067e6af8181033e36945f98de71a46331c1068ff32049067e0c08d5f036a060c0f5819f1b5e36e46888a0d197507ae9cd8c09177603545d4419f9abe0834254819f1c06141c669419f87760a3205fc0790ae2048c05f836b02ba1af41a687370cea19dc847817f850e0c8205fc0791bd617946af8c0f017e04d66d78db9081632ea05fc20d1c0e02f61dd852b0c6502b62538c7880f3361c1688005008e15c40918d5f0bce02f403c91231dd2016c0f580ad0376065c8488031096e02fc9a7915b1f721cdc24782d8815b0d940d18f99015902fe023805b224615c409181bb032e424401886750cee078c0749225039602fc23180b10c8e1aa433140bd808e15c409181b5037a0dc41b28feb209620b41db92491e82067c0e580b107e20ffc6f58bcf1abe081c319829d08d6160c0738ed70bfd01e66af85e700f236945f98ddb1a4631a410682b680f3179c63f8c0f003346243aa80091a71001605e8159008e048c8d283712061000600280011aa9001e1048010800300640028d590002001c02684191a9e109c0438571072e05fc03c910507a22d7c71e922b08fe04d462e80550c1e0f2c1cf84471236173c1634079884e00546d8847925ca47cc307807882ff353c29f817f09ae0e7e30783cb073d135e1cb8b6482ff12f46a7400782fe00040028d590032135c2928da7000e3dc2292cd4f084e4ee45a244d7800200146ac817f1a9e135c2b8853f2926274a26bcd4f09ae0de49e944d7878e171a25ec0151a9905fe00080051ab205fc00c449182da045c248417f8ae2353ca478fe302fd11ce1df83c51b4505fe00a817f1b61110681f85ec872f180c02280870ae2048c85983df2146501402f90a50019089e81387bc81e305cc277401981e200146ac825f17ce001400c8001072e109c113912916bd089e6ac857102ff14fc30789d2803300041cb80f1000a356400c8be6804f48041138026826700545ee401980323fec0bf8027240211040308132803311cc0249013003200542138db1197214fc3079272803305bc08b857107be12047a38019005e1312239c427268e36b2220c015084e4d1c6d143eb823605bc0de4227826605fe1f883fd05f903c60028d59000203c41f5817f1a9e35242398441041200541138bdc8883082c25e82278ad60f441138440897b082c00a842720da2d6a239c42717b644a45ac43eb82fe3fec6a7801502fe15ac5ed8da30416089c1ec844082ff0fac5e38d4902fe370a1f5cda517be35246dc81550d46082c049875b0f164bb4235875d102e11cc5ae822707d6261a252c3c3231d11ce7958583220103c60028001072e03c45e34461878e3fd21cbc0051b7d07567cd91e682ff082c07ec4d10a7e03d2078c427268d001e0bf920106d60752002c00501e237ec1cb8005000e03c430b80fc88034cf4871801b1eb90e861089134800f001c9d3839701e200142008617074110061088bca872f03c42004267a45a1d547b640f1816a03c462b839701e2099c9078b5288bf00f4a4e4267872e000407880071b3e18747f18427078a2f540208309231a47e413341d5804e1afc23e87331d520752186c15f235a06dc79c830c87df28bc515851b147104269f0847d02110e5e0788d8883f7397c6694163a7363f9a078c00507dd001e0028001000e03c46f88dfd1bd215c429f816281e3001c00280f103f638741cb920f17010e5e21480151c1a523c9858c148673109c9d742a38c3a0a8a078c00101e2001c22f853f0c3a0ce41cb445f800e0004078839507b214fc6cf857108a7187426b40f19b12001e00280f1000e35ba0edd48518cd001e00081db000d03f60f285a7169103c6003800501e103e636689de81e3185c2434007800a001c6b6400d899a00342654007800e001405a80f1016a001c07c9127165903e607e8000800f00146b680f9291e001a07ec42f09a2411a07cc0b5000203e463c8e0100b210bc30885871e1d03e607c8d78814f415c1168763014d03e60008611085613449ed400d88be03f2003c00d000e001407c82e2889300545f842e3802a35aa07cc00d0002001c05a94af06f200545ff853f05c500360038001080202d407c82110802001c8f387591cfa00349a48e00801b1004000821123ce001c1bc80b50eaa1d7c2e7800c880300146b6400d89a24b5c33887dc800f00340038401000a0f6430b82a98b22161c1e28aee85470f144e7400d800e100430b8001000a0aa45fa926f0fbe0a8c0068b908547185c5fa926f0fbe) (ReplayFast.packedGroup 6 0x1b9c05d8de51812010470080c7024601b41089257005a25b43ae8755045e041c3c98e530ed644742c08335055a095205dc047024602ea066c005024e072430a81270142048c00280cd028203a2066c0050d36049c27581230dce25b44ef80cd056e1b3418d822b04ae26dc06789d0856f13ac37389df019a05743664127800a049c30a825c824f049c12ecc0d1bd2431c7024127818e13ac2108123000a1b9c036869b04ba34dc15b81410bce1234042886912da277c08386c70ed60bd4342868b0f4e108c4f089bd22ee049c05342b78d3613ac373828792fa277c0b786cc84bb1a6c27586e7266e120c4ef86cd1f2a1b1a12bccdf175232646698211056d07266068de91c4615f467040cd8dce033466f8ba9198e218c26882ea81d313ac074869b039203340a88bf30762302a066c4eb0dce27a451b822b144e11b4066864b1bce4a1c5f9422b975a199c9ff41c989d6337c5d483a9198d03a66068de91c4609742a68ce0800b362c074822b000a180c12b4005800a03a4115855f03920e2a115c22b01d2362ca478257802a3862115c0050abe03a47f18d8b21a2523c0918f2d01e208ac20f940d04760a1c12b8c6f058f314c126c24d188d0a1e163861d255509361c38c36845700148688d8b01d2523c7f1824d050e095c078855f02463cb428b82ed0456319c61d8c6106f6109416742ed802a30f46398c2d01aa318a167d3a318d5095e1df8256858f11cc161c0151b4636c46878cb9053b035436d836b1a910a1e6c58429000a03a4126948f002a385c6f093ad19b509fe243839481d3362c00280e9002a444c6c140e99b1600540748287000903a600280e904fe0f7c20b8049073a16240fc855f0246394436c86a90e621cdc33b83651fd6428a13fc0052226362c09f8d8b002a03a400290d1053a043c19b861d04fe319c85591c718e509fe2148015021e3e7c091855f04fe1d248f1819127c608343f086611b961d5c3df86bb05fd0a76002914b1b1603a486883370526187413f4293802a31da13fc42923c61f843ab80151bc234cc0f7918b1c1d095e1e28c6681d303a46c5800504fe362c00282571b16001400a90d1222617a463b428d88d613c47f68f2a81d300141468d8a8063045c02383df09020bdc1839063006203a2146c015050f444c6db411f8ab60bdc756811e84ff0054a0d4257802a444c602424d8abe045c0b681bd06d604b20e4c045083e026c0438123035a0f7c85990630bfa07248528f3303c504b6022816d20e9000e2168059022e05bc0db8183025a000c72a421d82ba06e20fdc68922960b0c0fd41e98b0e0cea0d0ce1d1b72380463c842d07f1021613f82ec800b0014a47808480f7018411d8e7f237606840e5807a810b362c0008005083e436c0a0940d010a35647f183971b8636b465f8dc7004e36da0cfc53f09d902160008005083e503486d8173010a13046c5804501360e5c0d685850c3a35a42fe81af05e102160008d8b000a107c86d81731fc65034042417f89a61344697410f802a32a2042c085017b00547074085802a02146f040278a7e13441dc919a803310a46444005800200147fd8049082e0f7c83c81f908d600645ec8d8d1b3632d496d8d948033044c0138019012704fc6074019887a01241ef81f908d606b42c58589082e41e427c8ffb003200540d886472192141432a86a90c0a07fc04987550eae19bc3f094711af9009e1ef81230ae201240fc81ad0b16162427c841728da018499883b32516128c1ff86470d521814087873a803310f420b90791ff631fc7038e1f1c4a338ca2681b11a71001600c8d59000a0f646c6861d139e0f146bb40198ae200141ec812300020064013817f17b62f8c12683c515d214fc5f0841b0d7602f422e8d2b267a07a46a48ba10b0608745d98b8f008611ac0c280b9028a138c1c9417f8032048c2b8817f1a5608742358bf9023a160c1e2838d1cfa1f8c959417f803215c45fc83d9183a305c29f8452804f000400283d9024615c4013817f08361aec05e845d1a564cf40f48583043a11ac238847b219218140ff8dcd1b5232dc62d90d51a1905fe6d68019065e32fc6e38fd31b85009e0008005003215c4030819f06d61af4013873b0e6e19d433b908f202a05fc0a081eb23121d6473e82571c4e33c41e2909884af46243ab8338833f000400283d9024615c40cf841b0d761174695933d03d2160c10e846b08e211ec864860503fe37346378df9199e4354693421d8d76106c1ec850b099a0ff420484dd0cea4a2c2bb82fa833f000400280190ae200140cf901503d73cd46fc8ccf0cba37ca0cfc3d9202a067c7138cf1078a42aa0cfc42708a60c2429f852c803336fc5e78d6d0ae20f64091801908361aec05e845d267a357c0cf81e987b245d49db8e750439067e2428041041a02543aa8c7f1a7248b471240198ae20f6400c836b0d7a1cec39b86750cee423c80a817f028205748d18041011e1d5463f8d391c3e509471240199abe40542f281d1041a010404a87591cfa1d743c98c7f1c3e338c84c90d70b7a17140f44005800a006400a8598800b00641718001003212f400286bd0ae20dac39d86770cea1cdc8478123017a1eec168817f0282057405f939b002a2e9c5ff8c0121ee2ee2002c2e3000a34ac2c1857108361aec99e93e1033e4e6c5d78bef183a))) (q (q (ReplayFast.packedGroup 6 0x362c30f800f802a08ec4d8822d18ed000e001909b005a003c1ca402d9b12003e001838b0006426c016800f097900b66a7800f801e0014001811307be3fec0168b8d17a210a433d80ee814f10a42138b98812f10a45c9402d80063fec1ef8113001e0014108909b002a35ec627842901dd003e29780050c2a000c1ef846700063fec6c28003024614bc0028615071201b434d800f07460f3404b8bcf226a00b40e2875d07da205c1468e64801f001437386150a5e000c7fd869b1f7e043400740978fa61dd40368107044227ba007c69b0a5e1854373800f19562f3c89a802d038a124c0a8875d07da205c14687fc801f0f7c0918049090205bc07280e7023e00bc2224003814e35540538d4b26ea029c62480030852000c00280a7012e3f8c0078d5124ee07fca4780050b0e11cc055400f8c263f8c3738d490d9a1a7400740a7814e000c04b948f0729029e0028003012e029c05d861f1fc6032498990d1076e0ca448f87e11e1a35bc34d8f888193523c30f8fe318d6319c2a2869b084a03240b384428193523c1df8c6681773f8ca478015014237742a281da814f523c30f827e812f025c0538d54815b10a400a93ad0b262f72055c6130d364f1c25540a7812e352c04b8bc726ea000c04b93ed1891025e04b8d730006025c1ca83d90545025e04b8bcb0006025c00280a7002a187c6b59113189a44541f980372731029e2f48002812f000c002809707b2187c1544097812e4dd4001939b002a002c5c94097a95e000e0018d4e805b054434d9039038a1d6c1f6940280073624002861500063f8ca478123012e37946ed869b005a331c053817324ee07fc06485cf1f1206f4408855b1925029e7f18de50d36185437380f8805b000c7f180971bca001434d81230c2a011474083f5014e00b44ef40a782da37943738d5f0d9a0d4451b8ad9029a348ca0c81c302c1025e0028615090d00b6022816d012e048c18c831301ce038c1f584b120c5003e2c385911619000e001800f047e31f2007c003014e00143738211001e02ac0bb802d18a2159409180b521a245246638d231bce20149d9402d82ee159409193e1270200b418780bb29923142055c003014e003c10880050c2a02b40239013015502b600280cd015a02d4868864b1bca331c691869b064d02b66348c79185e30fc9fc80ad0d36134c4f89038819b048c002815d019a02d46f28cc7021209ca066c2d718d102ae00280ab18fe02d48688de51a46376c6f3869b02964ec477c40aba6123142053c0dd1729003e0028d5f0d3a083c30a8003001e444c05380ab0342033405a8e7f198e348c4028de6819b1a746348c2f08de06d43ae40ab9d324f8476c9380814f00143738fbe801f00146af869d041e0d4430a80030dce029c06780ab090a0a3c6348cc71a4600fc00740ab8aca048c270815f018245240668d5f18f630bc0a78a37143602ac1a0849d07dd033e6af80050dce02ec0b890e921a230fc0a48f80814f00146af86e70d9a033c2f280a70bcd033e34e8ad9146e06bc58080cf21a231a43d98c70819f15b43d9864a814f452c9848c7b18d24e5463c40039b12000c00280cf014e2f3c30a81270aca05dc88980e9038e379a093d1130142049c34d81cf1c35049e10886150142049c01f8f3d1eae0fb40a2864b1cca37920a2c3ed07421d6c3c583a507f1029e06780050c2a000c88986e71abe0d44107869d014e2fcc5d48c0b02c606845dd80b9030a05143f6877f036b205c9d541a18aca0f6409180050dce057c31b8d3b0105058e36685e5089a2b6451b81af1601049e0f48cc6819f4054001402d82de048c04280470aca11f4a11400384ba303c0678003000a1854016855b024e05dc170869708b64fdc1f881630392338a0b1c2110ab6048c0c881fb23520e84250875d0f260c32093c0050c2a0284170869b0341042634d80c8819f029c60740cd8ab6048c0c8815f0369029e00286151abe1a741704003800a1854016855b0a2e048c03680c7014e000c27581090a5e27bc5488547020d000e016914b000a18540018bbb17e630245fe84d306f21a6c2168ce6800700b405380a1000a0684108816f229618542ad869b03d2348c6ed84d30296283c51b83130005029e8a580050c2a156c3738d5f0d3a029c87e93e127020fc433486c90d0a3d9c0cd8ebf247a1782053c0050dce179c143402d805a029c6068ce1007e42e470240c9819a0c4c76289ef141e032453940cd93ee2a7451b80c906162ad2053c02d019a048c00280cf0aca058c05386970d3a357c0bb93f708d6049c0e48bbb17e6302c5fe83790086061402c912b223a17744f641c98c2a08441d081430eba28bc3c987071eed049e66f8ba9198e334c64c821106f2373402c85dd2255029e2b281c902ee049c0ea8bbb1816061426a842f014d075630a86e70422050c5178a37141e0c4c2018a1b0b7e1bec51c41c99abe07240ea8bbb18160d745fe41d58c2a0b820e4ccdf1752099c64c4163800a033401680cf0c2a058c34b81c917e62a846ed41c9824e303c0af85650a1e11ac050812304220e848ec875d0eaa0edc3c98e53061a060c88e82b482c70014066802d019e18540b182e117e5058e093804302c6057c2b280e9842203a2093c0a10736337a074c58703a9033e05081a0805b033400286e70176387430a80cd000a) (ReplayFast.packedGroup 6 0x9aa074c3d1082e0e64841860681c7423c96a86bd064501a635e806880ff01fc5ea801925124d0a03fc01901c600e40748479201644141e8863f08d2034429e935b268650bc03f814f189503a60718019007235841e5921c81c72f4406ec479220a0f4431f84690aca03462c4858b08f2105c8b19106819f400c00b943d0d85033600c80cd21da0e9c40e40cd807200649ad90ed0b1901fe01c807f232d01ae275871b192100160028d5680d3188c9f2405f802a2d2a002c00516a90176a519175249610e40449187288613a485f404f87a210dc40684970ab6416c00b806b1ce6167c1ce864107ea4014298819b0dbe01a408a8f4a80633a1476e401186d206341399495022a4de401182c8800b35d400880048057084c02e401189d603340678011227a4e240158031183900ae8ba8233249639fc89e843900ce022420c804d274a41140158035266a03dc1da8e7323e500c62138e7f030645d4119924b227a10e4033808909d62f0c0688007175e2fbc08c827d02de1db4073849f243e07c41da4011802209a49df947500be109402791091a81004621380dd1cf24efca3a904503fe0504008837b009e13442138d1f204e1a8c0184011802234ca06ecc050b9e0f041bd860f1db5033e06680cf227a037460e90951c59037606e90951b39037673f81832496307c5e185cd01a314fc21386c10916170a067c0cd002a301484a8e16819b0f2c03c913d2496020405dc7570fc207b2056c4270a7e149a040cbb51a11017e8848e12800b35d402f8c5917ae00145eb80791b3a105c87690a7079636641258cb280f710fc6b480d11ac501e600a8d8080c30f2c01c84290a8a18643f790eb151e0d6202fd0951b3a013493e947518b210a40278d08802300446eb404f800e359a024cd2125ae3492018c7f504f100b6104842900210016105842920d9000e0078ffb0006003c0189113005a362c9df813e8007013c00783d300c2017c01880030c620dac024857120f6001435e916f035a02042fc933100f20c7a027c04f00be00b46c58003001e00c49df80490c16044c1ef843d03f206c4235801518022ffc32a8508809f362c0078031277e00b4099800f022600b46c58031277e013c00a8c0117262974601402d801e3fec0018631006218b435e800f082e0dac024807b000618b4318800f006202b42af86bd06d6012409183df03521b6439a8677005902b602f8d8b0006182c3dd8015017a02b429f8d7c80bf003c02f8002815b00549398ca880f701841e9916f21da020480d85f90b1215c4889907b063e38dc03cd08f1f1e500202fd0f10c5901767a183ed01e900c600780492026000c007803100ba00140d685f91cf204fa02ec031001e000c02e81ad0bf239e45e7405d801e4c3c5e78031801e000c318808d07be048c2b88ffb0092518477594050062017c02e8f41167e06f40c08191031e03cc006400f801e074403d400f801e12f403c4093a3c63c5c904407b801e352c03d800f0176024c03c80030c62003c06680ad083e4434a06948f0585033603c800f00f60f14a538be10006182c00a844717ba1f843df90990b2502ee7f18bc6815b003ca478472812701e400a800f00f6024ca478d4c81272e3c0568be480f701ec0078d4a80f7000c318800f0c1601e4049807b1a9248042358041078a46342148c4880f7000c305820700820f1403d40938006182c0078079008202341e28c4927de478c2148bb10fc24634855875708d6328c8c5834680f74fbc6244079801e353a00cc4270031003e6ba8079001e3f8c0e88bd71b160104001860b04060f149f78c5880f3003c03c80bb001e3f8c049800f1fc6000c305807b21a21eec0678d8a80f7362c00a84c900f502fe144923d05020ac431d86e480f7010462791d127dd01e6001817709de18c2007cd8b001e01e405f8005008a107c86d807b05c502fe0078079008a362c001860b016a107c962937d21b6050403d80bd1e8a434498983b7017e358c29f84d12336329205fd48f0f5e02fc23680d5033e341205fd48f021d01e6007948f00f202ee1718d8a80f3362c05e8003001e01146c5860b00f2107c88692c5281a043c021846d078a530c1634079801e02ec0018d8b0c62182c0788fb10556005466182a519b1003e066800f1b160b8c066800f000618c406690d11b1603747a88bd1002a01e42778141017d03765eb80cd001e03346c580030c62037400a83c52156336a06ed0d10f5e005498482d1026903360668bf9019a362c06e82e3222607aa06ec0cd1b16405417140cd819a305c6c580cd190a10a42a440cd819a362c06e80030c16529c1558bae81bb362c06685ad0aa5033e00a851306110336066800305a218c2066cd8b202a000c00a860b027e132402083c527de0a4a03dc07b22e9032639392968177000c31880f1025900b603e808300be078a007d0d10246000c1ec9175243e4edc80a8083230a461c24a849b0c6219dc31e8571132500163168003805a3fec05d802d0006003c20b901b0b12162c00286e70d020f4c8b791a70c060124889907b2306034400c8ecd2662500424f80c91826151412240c9995e4a8c6c740bb801e000c0029113017500b60078003000a444c07d400f801e12f46a7800f801e044c016400f9b1600143738681001d02ee0d38d86805b000c00280fb21a2)) (q (ReplayFast.packedGroup 6 0x15ac7c9850f07fa0a6ca0a80b1017e08e40e982e50b920f8a03fc17102360322034c07f028201a203fc03d078e15ac35d80810a1e182c9f54069878e020491a9188803f05c421c8089083615ac35d8f9327be101c2e4846b003e46342bb860b213d00260048d5680bb052c77d4009801201a48a780050012017403480cd1b3a4a540ba83c700fe1594801846b24d639f43f18da10c26247c6cc407f9eba005c9bc80b1046601fa067c41d09c205a420040cd800a002402e8069252a10747ae817520d615ac1b9801716f207fc9bc80cd07fa400c288846b0d2e49ac3e288170976424430593ab1b3903369bc83730162096c84882c1211101fe0ba906b022a159412c81bc80d30174004800500fe442421f83c7071201a43dd80cd002a02441f18e191c26150c19f40cd80d204fa051c23522fd01a6884841b011210e45eb806907ae019c1e3843f24964e249bc94411cfe0a541b681250aca060c06681bd028246243ae87550eae1d0472787e1014648642238a430cda13dc6a340818d760f1c858853d24322824165406980ce4e249bc806880ff0174004800500fe02041ca8081087e0f1c18a40818102510421c8067087e4d9c9c49379052a0db40668d65044a0b3406740cd82ee10e41d64081a6522f5a03fd10900bb002402e914f00fe0174004800520d607fc8b68c5680ff0174004914f01020174004800501a20854214841d007a0f1c0ba920d1efe159403f838f08d6143426780cd279e359468382771b2d03360ba841d078e3a047bf8429019a1d8481181011ca62de43ef844719e6184c67b40d1801241ac02e40cd991e0614657408180120174002817522161554235926b0f7e316403fc03d0852118202ec009000a02045eb83c71ee6006420d803d0122033403f8833088e46340ff87e108d61d5c57b91890d8a15948ab805d097d03361e38f730032024420d8d9905e615946d08d091232138440d87e08123188c0f74081801200141e380811ee60244065d1c70836005426d8555269631dc6328207200e038c75d908a81230f1c21485a91ee6471c20d84db0aaa4d2c40d87e10122111a040cb9b0012001400a8c0500aa10a414185ae80df35043bb8cf080130014004806f0196364c8848f45019a00540bf843f0f76385c709841f04324df486c8141002a00f41e3853f1e3a466c2c18081192d0336037938900ce4de400480050196364c88483c71b3a4df403480cd0fc21efc02f40cf80ce4de473f82d905b649e4144866924e2178c05f8628819700240378005078e0de47a29109019e032c088836927a6350436d8cf081970014004806f2212033c7a280cb000a0f1c1bc93d30896358a067c03d1ea24782065c35f265501be0378c5881030de490c87e10fee134c892913680df364c0048005007a0f1ca2f8d9d04324df4137805fa13232ca004c05f001200140378d93019600546c083c72212019c925938926f201a406687e10eae0202066d303021638ba065c3c71b260de400a8e17227a492c9d48e2d1a8604c4981406f800a002402f8c17183e00541e38c0500ce44f492593891cfe4de408e8c1d1786060c29f84d1260614043ef80690fb2308c94d8139096a2fba034c295052e15c433b80d080c34d34120405f800a2f5c02f8c5908520154141902303060f1c8558cb300c209ec08d8da123120504821405f878e32142d48f730852015414182071bb207fc01e836900d2182c30c805f1c561efc15c4069885200f41e3918d08be01bc6e78e590a7a032c78c405f80aa1d3c3b191d520563c92004c00500124ca409f4009800a002499493b9227a0472004c0052652529c9dc400580122d1400480051a9501360438437003705d47be4005800a006c00484770979006e004801b000a00547ff8d4c80370024624801b000a002400a8d4d009a03746aa404d802a01340678db2809b01a400a8bdd019a2f8a00dc009000a0054a0b8d4c800b00146e1800980362d2400d805f00360014004804d220a2d3a07ac2091acd0026002801b169e002423b8b288013006c0028b4f20162c6c59c92f11686050c6dd87550012505c5c240f38cca3a24364401b803600146ba8e831b2503c601d8ca681d3106c21c80e881df05dc1d640e98112136c0e682ef0ba6153c24b8ee124820c12071c54f2465006e00d8d7480bb15940958344803701e400d800500b9028e1f2842719663bfc6a0405d88ee028c02e40d18c463cba02ed2f500ba3642051cbd125ea3d44894401b80f2013c002801b017a00540518c4f0966033e978801519fe482c72987df2621028e00a8c4f027e02f425980151afe4bc400a843f06ee33fc7268ca88037001400d80a3019e01a600c83d1220a005c31f8479082a01a483682131acd033e0518b8d17a6033688280170c7e0f448058479082a4bc40348bef175e09dc5e140a3803244a460b406982ee1594034401b8036364c23c910507a218fc2348d9d01a2158c51f407f8c32323200dc01b00fd01a635990032879006e00d8e2902ee11e488283d10c7e531c2b280ce8037136400c8c1700720f2c22387e10fbe1f8c3ab8e530ea240a40a08c5300aa4e0c8ea8a05014608a40ec810103060f4460b8217082e0da40718069019a03a413681b70bee0e641ce849f0036005c9aa83ae81d30da48768217271e03a495b8e9f21ca) (ReplayFast.packedGroup 6 0x6f206ec16f2329036e01c86a308823d0a068c60d0389022e04584e105dd032e31292de8187370c8638e0e817f022ca3f40bd81b62d8205dd3c51bc102de1068b04816305cc10a92ca803301b400c40ad829213da055c03d01e100be14a9000805300a401740a7883a030a04fc4e70275025e0808183007241ba049c6211fb102462a8845a800b001429940838ad24ff475d823d0371000e0018d5e8103000c2a54079800637a2037c0031bd901a60018ce480c3000c6b6405f8006361a026c0031a9d00ce0018d8c805b000c6c2402780062f3a00ac0031b15003e21b84db05dd001675d8530800710fc002804d00063162005c6230fd100260df80348007002c016800300be000c0048005002a02846f08619202a0f640138dfe800710a40198009087e00140078003147e0f1404840338006182c004843f000a003c30c8dff06e61aec2b5873b04be1cdc7468dd11f163adc16f402d801600b4019805f800a00541e28d9321560b9a019c4290065009e01390508067005400480051ade35ac88990150a7500b6004843f000a003c997802d002a00141738d67078a024a016c0091ae9009e0028009087e003c0ef8123000646dc311857115060b4c030900906b60602005c003000a002421f8503001d000e00591530005007e2ad91a08007007c0028003005a00ca001c01f0066009c002805f0006002c1e281230c32367c2b88a8305a601a40c1815b07f501a60028045092205b4995940900f1009e002948f00be0024001800b078a048c0228d65087e0c946bf8429004e32c4248816d00f20b4c0f08d9f08b2151425a8d06804f001421f800900060c94214800b02a64f2406a80270a7a341c7968d9680bf000c0028fe31b2100ce0018bd4805b011493e400b800600246b94003801643cc02f800500120cac00585e9087e0014001800b08524d1c0198069005a002c0378009000a35c43079013265e00dc9b08d6e80df00b40058069006600240028d5b1ae203f4133812307b235bc67e90630106057c80486d080d30014889802c8067002c0468009024100b600a8d4d0016005400483e91ad5002e005802d00d2007c2c3860f000a011493e80090b2200cc248816d265601e40378d6680f3001408b8fe91f7612c4011919f206101be08b8078806701bc002804524fa359c00283c50c1e3f8c1bc80d1006632b2037c587078a0014022927d1ac63f8c21f9375202613f40378caf02da4cac16981ff1b1e02ac6cd406f8b0e0f14307806e80f3078413181b304ca11645688f13146a0b74560406f8a32363a034c60f005a0f14002800b005a10fc9ba945100d22f4c0538bd109a202c2034c60f005a51440048591000a10fc9ba800b014e51041e28015000a27349a083d9008632a202fc005087e090c001402d801600b4034860f00f20014a47800900de017c6b54079801235c2034cfe3000900b60048bca801710fc002800300f2002c03480050ab6048c7968195076e0014022927d1ace161c3078519024600b40b68380805b00140368383005a323a034c005222601a405e407b8696296a03cc015000a00248898d6a80df00246b7400b802a001403b806900de065488983b700f2002c5ff4079884a025a037c005222601ba034c005222601a2037c009089101a60028fe3027d017e1bd83bf0065013603b8002803f10fc0018004801300546c0909b000900063168000800b00546c08b550012001412185a1001235d200cc24303ba0aca005c60f088e1f843df837906c100261e280bf003e002c004801916a5007e00c843f017e090c05a8b29001300f400485b7003d012e0b487a0803f002400f803d078e3f9a00fc019001210fc121832c80332d5403c801f0096006400483c70c3a111c3ef8e53106e3162025c05f009a012a02fc0cb003f007c9bb807b003e012c0348009023a1b1401e83c70c3a27e200fc0ad003e012c0048243087e01bc03d937d00be090c21c8f4502ea41ac7b491bb1e260a54561828105be17ec07f407b81d2012a037cd6700f610fc1c480090486012c00f80e900ce0f1c037407ba6fa007a037cf4502ea020200fc04b00d2007c074811c803f01a45f7800900960804056803d078e0de48c6844708d61f843ef801f175e03a460e806f184607742dc406f8ef2453424c84cf09c205043ea8bc30bd607cc7ce401f878e002405684470fce1e4c0348bef0402007c7b28c22803f012c01e83c7003d017e318807a80970024037804b016e01a400483c70176027c62c903b00bd012e0378009009602de9078c848097012c2148c588097032c004803d078e02b4223918d0fc21f7c23587791ca6012c41b80dc80970024025816d02363ecc07280b7106e319493d8c4681bb319461b824d08da054c27292231911032e0348009017700f42db8b9a815b1874004406f80ce10e4034800904860f1c6c98bd726fa44f47a28f6f076a39fc245818300de2004056406980f2002405d80e304060f1c01e8f5b0eaa394c3ac875101ba032c00c883300d2187c64640e38012080c004806708723aaa05dc0090176080c1e3803d1eb61d5472987590ea2316406ed3ef06ce4e0a05dc0dd001202ec2cb8e26817703740048203078e02ec7ad40dd80ce10e400482432379034610485cf00864dba066c3e9170d02fe0048b548163173c3d140818d76)))) (q (q (q (ReplayFast.packedGroup 6 0x13a040c08119e641546fd40818102125c0758d748103029482a8cbf25e6336a01fc015023a00ac2ab807100720154219851700263984a328dfb199e04248a5811b1e4637cc6938dd1070a134c9f986a304261d743ac875b0eae205c3a8878b01b613fc1f3846b007e0edc1e192e31bc101c608e802b002a10cc2ab808100e2047401580150aae022c208925e811736748908d5680e3047401580150866155c03880819cc251f2038c039002601c465f90b919b501c608e802b0102022c047914b00e1023e076808b823a00ac7078db722960f240ee93e71a6501c66e180711a2d020600a811d021200aa01fc03900aa004c3a78763289500ae5aa803f010200ac0458df31bf2018421781650ac2349c90581850ec61de43c48129015a37ec6e886c502f9022e5aa80810056022c713842f0216370c016811b0ade0fa43b68e291bb210441e4820724be433c7ad81c11c1d022ea20802a810300ac00a803f01023664217808b1aea023c6a183e901a6345a047cb55007e36640458d750072023c6ce83e924ae355a047c1590eaa394c7da8faa8117022c2089478811736045aa8d99007e35d41de811b0ade48bc0aa8d670eda431c6ab408196aa00e402a813d007e37e401c8055027a01c4709843127e61d6473e80810ade39a40ee8e2d1cc2371a040c03927e61d643a885ba80e300e49f987590ea21d547298013085a0c0472c881e807f00ac82a80148057004c6594021824e2dda007d2450042003a014c3db24b1004e0098014801f416c9229447001d004e08f80990ade00a4009802b1b2646443aa8e53007e3f84211804f8116459201fc22d002500ae0098029023e00ac217803f022638a201fc02b038e004a015c0130486013c014856f0132047c02a803f1c4e38b48c882110eb21d440ee92f30c2244847388f5300e2384c6fc8231045e040c0828431081a1e943cf844f101e1ec431586e7010200ac1ab4013809e00a404c801324a604940478e271c5e0344716408f8ade026400981250052047c01f842f013e51f46f9840d24be383c1e189cb011e05040a7809706d23762047c42f1dea023c28e810f0ea9027e08f80990026494c0928e4d085e15bc0a891911dea1d543ad87c90f16027c71883e91bfe103492f8e19094a0f0c1a9409f8a8252342ce89791a8605746b24013823e013c6e3842f0052370c8c887551ca63f843ad878b0eb21d443ae8741102e054477a81831c9a345c3ab84d10ade026401f80a10026372405b8d590b3a3dd42a08d490d2e13ec77e815d013e11ac3f98a210dba52fc1e189fb220e12546db401380aa173c1058012816f1884174810d1b6d013e05b8029009e51946f9404f813202dc8c887551c9e013c72984330ade02fc24590e1249a02ec29940bf813202dc08f91910eaa393c02787c90866493408c8de0809f15bc272804f1a4e41c40c190e11dc902de2b7809908ae00a404c811f017e02dca3d8dc2817f182c92d811e814b36b49798de08053026492c80291b31022e305925a8053103c2b78099007e022c99e92f10d2e0294014933f024a182c0728d7280530294014808b25e236b2052c099023e029405bc12528f90296014840f0ade022c8ab846b023e0f248eb81231df500a6014808b823e393404c808b01e20292045c11f1c9a10bc05b808b27ee040205bc11f1c9a0264052cd17024a03cc6a183e91a4d022e2b78099023e3934217811107fa499c04580d30185022e30592c10d76347c6a3820d1f8900a628b840f0ade047c01f84e1267a057c8ab92f10d2e0304235847b08e2071c061816b0d761abc36e808b029e02dc3aa8e531f56060c8d6802913f5022e2078dd11ad2432405f8dd7014a414a014c02308e2103c91b80291dc2022c2bd82988223047c726842f081e15bc078850d02ee040668f8111016d03c608f846b08f251dc69340c3823e04046b28203029e02dc3aa80c301e2350a061c40f0ade030a080c40f0ade047c061840f0ade05dc08f81431a863934716843309b63c7c17c8005092e425c70b40c3a2ae4bc423594771bf502661ed8d7501320edc7b940b7829e02da04cc3d507b615bc20883b70132189473081d7084635d408f803f215604ac114835b0186206c7fa81410cfa3602061ce0f1bb2053c33e409987aa0f6c1db811f0132040485580c2820336b40808df281330f541ed856f023e00fc050812d1bc236b47d6874d1ca60262096c3b7023e04c409683b7158e4b040a18b18826336dc091867c825b42b46eb81dd029e43d2095c03f1fc22a043b187570f7e509c8c44127a12e2d92079c56921c2494c20784791ed652fc285817701e5049631292dc8247050c0a782d4823f2d5408ec0a9002903f656193c0802703f406d86990d42394c01c8055297a04f47d5801306fe0df40c383dd03f9046621684a482274644088c8390ea903f62e780fc821f1f24252410d8ec63eac3e5874f085a0f0c72e84a50a2a076428e85b28217080c1168e38821305c423e828a820f10b41e18a76820305444d340ff88264b4204bc097037103f62208e92814b0ef4217803d00aa1f143de87c70fb6394c3e487531f5602948d591d50a3a148c12482470e2103ee0fa873c81a3173c10580d081f319dc26640f7882651e2078c22d0bd503a60c180ac81cb173c1058f3c81c718343174097812e) (ReplayFast.packedGroup 6 0x364a040c00522ea007e0038bf9003e3072034c005086a028a02fc005002a023c0028015086a00bc84380150ade005422b83b70826173c0348bf917de02e4351805e80d300542b78068801302243218641018a0022034c36d002a104c003808104ea0afc84880688103001400a8413291610d45e885d9005e0a5c00381ff2676029c5e98bf9028251440718c2280d31b8c2f08c2280bf001403b8b55007a17642c380ad1029007e0028379000601dc5aa8bc3180a135400f4033800a101400d8fd10bae020a016d2e1000900460a68209001d000e05d8005002202fc0528033281e01dc9258ae7000e000c040805f005a018202fc05f00d100b6016820708dd00b63ac8e7d213200b205fc00500222be2019c033017702ec0024033a5e202040528033000a001c0528011000601dc02fcb55005a017c34f820726b902ee0528f45004d00460088004810300140c683730ae206ec002818d000a5254040938b022902e6002843522f2305c7fb8df2812f025c00240b7800a10d405780b3002e096c72340ad800a01dc5aa8a2925fa02a61048bee814f0a7c1b18316814b00140528435005e06342b78e6d210d02960028435046a067405940a19b3e161c6bb4093800a104c8dc94b90139010600282070081022604480048117063410e4083811210d417740638d8a10d404980890822001c2b4932502ee0f5c03192c08083010404a81f70eba1d5411487411c9e03a4059407b8106521a031c4b70bdd001e0029109002a4d642ae80630332022c03d8006813f00f41de907c8117066421d808a80c700540cc855f08764d6403180a106920d2c04f85348143157c0cc920708760f3a04fc4af21c101ce01c8f5b0eba1d643c9875104a63e8c03940998dce1a043188a40812f10d49264091886a03fa047c43525a1022e0598aeb0471021e209836e8107436430481a52099020600a8055886a0012025c3bd2155010e32b8a7f0df62a7a01dccf5194233b4007c2c5001d00de0bb840f00aa18aa018c005083e005421a92f707b650d473c402ba6ee359a014c1dd1321008e7a28004803f39a4215822680371914928401381120cc2007c5cf1f86134c3c04005800a3162005c77f0efa1d043ad94a92325001e21a81990aba41fc9ac8b070fa208e49e084af003d001601880070026001460e8027081e002c0078c048017004c00d8007183a009c0148bf9081e491c5918e6927e21ef2002c0071b3200540028030800f008c005929d000e00b40bd800a8047001c0098c172882002e01180150062002c0158037031632cca2b80a71b5a2dc46f0803b00960a840c1810680470054018800b005600dc6ab8031002a00ac00580a71966010c0158031002a008c2b3800b22aa11ac0c580810ed2006a040d47716ed002e00a80a91a122d54659803b017206140158015006202040118fab146609dc3b1876502821efc3a8800a80ab159c17e91a5240212e4870400ba8ae006c0058e691b59002e02a801b00160a847bc91a48103005401880230ace00ac31384571b7a0ff40ba8b79097245ea01bc5612366033a011c0310056008c7418d748047008c02a802b002a00c47ae803702ea3a0c2b48413085e006c2ec8da101ee36041de808108aa075c80185910b0e020c235860d15f62c3c28d907c8103008c0158015006203dc6c083bd20d607fc7ae80370c163f9400d40238062008c0154071880e174c2ea85f3273d0166835817522f6143c2fd81d6807f41ac0ba85610bf217f407f928f08ad00869cb86af0bea19fc7709002801f0f54007401b80262f5c0108015000e006c6c8800589b6155c209843320fe519c0ba910b0122128425c80c90009006e21980071b26021c00d4021802a00ac6ce80210063001c6c940219b320084011cfe316a9008690b8d6702f632cc2b08277019e3422005c8191ba1001e08e8b550056005400380b1277e00c2003cb550016359c0158015004603dc010803f1c2638b42168006807f00ac011842f1b3a001e0038d7528ea3422011cd67079200ac00a8f550712164494e8cb302a6013c0ad897a80172d5401580150ade13ac050800b004600c60f280311aae00ac00a947708da00fa018c0a104761fcc4c48dac80470f6c0c4400ba6ee15bc84a82190c4a39848468ee70cca4d3c365800b006209c2010c0150046156c054802b01ee00fc0389299076e104c01089eb06f2020402190990f7a393c5a18b7709a602e4816842d00b203ec3a14081a53a2cc2038c41300424a641db9467007e01c40658d5680e301c4315829d1a2d01c60588d67009f0354684403fa53a32ca015c01317ad008e6ba9465002900860ad91b102f1004e01f811d002a00ac219855700262ce482a8b71009e2d948a581091706055c0108b8725fe439c2c383b716ee47048404021807e047400a802b00262ce40848b8320aa2dc4020914b168610cc2ab93f30eb61e2c269815702360084a2c8b8b00e22ddc24b924517da132c011801708d6120c33c84ff01ba1a7c5a34071802a047401f802b00262ce40848b8320aa2dc48a584330aae013c0ab81268043047401f80150056004c59c8109170641545b8914b0866155c027815707aa0082027ce61019900fe038803f002a04740158013010232cc00a811d0056155c21990550212452c6d68df31a4e07740a590f5076e)) (q (ReplayFast.packedGroup 6 0x11404d80a5005b00b402289f2805b012c6c880370059012e02584eb000e000c209809700da07742c88173004603ac06583b7030635cc0198cb10eee11b40468a4e809b03c40ff809d009a39e403c404d840a013204ec0f103fe391c0228003040a03c40ff8e47008a000c209809d040205cc6b24093812a0322036c06d0125015e02b8b54812b0f845aa4091822e2d52022c04516a9011e0238b548043106c0104033812e00ca014c029000501c61fb807080330064001408d8b0e341a043d011000501f67388002807f00fc00a407584060142035d2f30005018e893800280bf3f24001405b80aa3f6202bc05b00f9012e043801480831b9c07d403d83ba000e001804d07aa0342001c04d007a4a74001403d807a017a001c003011900f6001808d0096015c059804d00c610442b7811b020201d4035804d0ade046c03a805501ea03742a084d1000e10440078051007a4674235807f008202b203fc11b02de0fac04280e725720c3c2f74041809a0154020805080c7015c028803d009a15bc08d807500c602ec0518ec70171018e026856f023601d403180b280eb01cc86140638182018c035c14b0159018e028803d0f824d2202bc04d01d203fc03f93e08083038c0a480408097001c04840038142015c02f80030166012c06e804d01ea01441de805501d2036c0a1803701c6018c02080ae80c7050c86f80508097015c001804d00aa1b9c028805f0166012c06d8043015a050c031804101c5017674a877301010086231802080af000c0268057016603a40268059806e026202bc04d01ea4ddc05980cd0ad23d740ba8059002e12e403b80fd0379012e02680e90165000e028846d007a01b4003804b012a0ef402b90530f8e1d4c00180748097013402584130046017405d8101028e014406a86db09ea038c1b580dc80bb012c01184d1000e0144236803d077a015c2159053013e1ef4035919b0a3a1ddc056404b80a20174025805e80bb0144a3d805c80d70144063837900d6051c0a980bb017e00ac21584d1204e02ba028c0b1012e013201ac04f00a2165401a4051809e01442ed408b816a018203cc0b500f1001604580048007000c05e406380c60012081d49f0009020e0418004806f000c01b4101a6ca0012047c08f0009004e00980048133000c7b8408980060262000c00300010086044802081ff000c74740fd800603f2035c00300d50036044800c81f7000c34040e181c2001207ac95f000903ce8ae800481e3000c19940ef867a0012076c291000903ae9b1800481d3522c00240e38006352206ec0031ab1036ea27800481a7505400240d18006468c00240b5800a000c05a40cfa70e0012066d3250009032e96c8004819346d400240c5a2ea0012061ce7f000903060018dc8817f000c689406580ca001205dc0031a1d02e60018db4816f000c31840b38006370a058c0031b5902be0018d14815b000c68b40a980060dd2053c00304450296001821e8147000c6d840a1800636da04ac0031b65016e02d80048127000c0f240918006354a026c003009902360018ca2806b022401a40818166001203dc0af000901de722800480e70634002406983260012033c1970009017e0018be680bb000c5ee405188720012027c0670009010e001862a8077168c0024031800600c41c5402f800a01940e58e44801f02241eb400b80060882004c005042240940c18f63015e02cc5aa8053045201ca001c0050012005421a8069286215bc926802f0016003c1f492891e46421c0778e6d1b22060c0018cb108da00ec3fd906500ba15041db9253014100ee0028009001e0fa400a8435286200ea001c0050012002c00a84352862003c1f4802f00d24a240778d9106d23c8c003800300ee2d5469f8cef07921b6a007c0050016005421a924d28620024046812080170014004800f00860fa400a8435005e49342b780690006349c84384d51cda060c8128ccf1e46002c6e84043800a002400783e9002a10d492680071ae1003e002800900ee2d5401c804f012a1d6473e800f0792010c153404f800a005421a802f0ade50c40348009000605040a1804f1aca052464e919f210d013e0028141002a10d4017856f00d24cea021c005002a10d4a188f54801f001400a8435286249346b9400b82920b14005812e8013001400a8435001e01ec0048d9c8077000c683401f81220012007c0050012005421a9431183d00260028015086a4934002801500d21764003843500be182c31386e30076098412d8009082652ec0588093016e1b340a081a508a20edc0078d670d3a03d4021400f8bb235a4537800e80130054034805f0c4e308c00280090282013c00a85cf00d2017c305807716aa007c054817702de2fe460b8baf079213d2004c005002a173c034805f0c1601dc5aa800924aa2fe200fd01f17f10026002801500d2017c00f8e7f03264e24033803b04b6098421a802f0d2e1a745f78005000601dc9c7832304fa0d0c0288008809f001c60e403b800a0054034805f1c8a005c027803b04ca391c5eb404f800a005421a8069005e0db4843403b800a005421a80b3000e01a402f86270c1601dc5aa826b03fe0204209929d297602c404980ab055e06940a08451076e003c7f285d90ce635c44eb85411be5003e94e85d9000635a401d804f19fa003c6fa404f809e) (ReplayFast.packedGroup 5 0x1a740168dd0803b025c009801f003a2f2a013c61b000100864d289af0de61bec37689ab13420a144d6400980260134000811f03ba01b400580888003002404b8013000e0002004c009003b004c00840098042036c004801d0043004c045401d803a047c001801300b603343058d73076e00840134009823e000c0098dfd00de51042b2805501d2033430583b7003e0022010d021042200c200ec013003d004600880b48013001c6cd8d2917f6002466840138066004c2b08563016d004e00a80110026050420d8015012600745eb80cd076e01d400e8bd700a200cc30580311609004e010841b002a024c01d809700265104665802f0051008620d8015012600745eb802109c2050c01fc02f007a25ba01dc0110029008601980710836020c00a40138066106c009854f00e1007600a856124c200ec01f906b02ea3d7400e80208087296428e8a3c804f009c01bc09717f100ce07480148023047c008806d000e00a46cc40118006008c06683b701d2182c0088bd7009a3d6c018c75d0eb21e4c3a8803d0065008e08f806d0046047c01e83c9006e262c1ea803100222f5c8c487590ea2017c6bf40318046011408f83c9007a262c1ea856f131e008c01b80311c1a01347e54031879213cc02691d88047047c2b780070062008c0a0802f1c4e00a608f803d0ade263c02a8411000e03d4007899b28f200ec04780eb0a36147c4c68985095a01a4014849d0be21194041402f805e0af469d4023823e000c1e4802317ae1044047860b007a46243ae87590f261d4410180328063047c001802317ae1044047860b00aa001c07a800f28f20f242b790ab0062012477d9189008611ac3ac8d9b1ac61d4403f805f19ad012608f802317ae00f42b7804900a6021c279806d131d0126208808f0c16047c001930100ed010e08f83c90822008c5eb9479007a015486e91890eb207043a88f4d00a601ec07681830b4a33fa018c03d02aa083406c803100f9008e20880f5023e0f240038e81004600ac6c980430092323c2908d0a8093035465940439a0a0354657401ba30e010c00d80f8806f176401b804580222f5a01bd2fd023d00ce1288f4d006308a40298076805f00bc0f3402d806e03a200fc011016a00c40304011805a104c04b8055009a001c0118e81023e03dc00f856f01d6000c30583b70b9e011405581dd00da3c0400b807b0306012c6b7801102e600cc50086971f122044727804920e2329a025c059003d004600380970022018c6e840118b9e3f0c008881100c60122022c413013627cc052402d805a026471484131d0233cc0168023008a359404b8d73079203546a140458826))) (q (q (ReplayFast.packedGroup 4 0x19403b82290986115c305802300a2047c001801880170044004856f0026008400380550dce009c00784110015002600080110046047c2b78013012e0034012830300420024404803e8063001c02e402580261b9c008805501de15bc0548475005a0aec00b8f03023e15bc01e8650802f001c02a800f0822104c053400d8002004402a80ef069e008c028811f0ade001c00980970dce050418881a3035602a423a802d018601ec04082bb002e00940298229001a0edc0188def1bba10ac01e861b049e03643c78bf50f92104c252800f008652842e54031802215bc00380550dce03bc009831101520aec0168475023e00c42a08d630d3e00f402e8a6080630004008856f000e01540d181ab0dce03bc009831101520aec0618297005a11d40118051023e025c01884c7080a2e9478140318dce12743218ba503ba172a016c0011d7a1b3420880f280534afc2df8080804f009c4e489c70dda2702013c02713ce1c1c4ec40278dde1bec4eb40218436007a00ec091008e015a00cc0010022008c01b4013802201543738007002601744d740138da600842b78010801301cc09b80088023047c3738041016e0062004c0cf00e60ff403d4003807239ba000c11f00060004009801f001100060098011023e007401c8027012e004c0008dfb01ca) (ReplayFast.packedGroup 3 0x25c00383d50206038495881d3046e125408a867706e2006c1d580df01ae00d2001c0110006000404b802300a2013400282010055001602882031795000e00886e7002615bc002800900060c4c016400980aa00c2001c0050dce0044001811b001200340b78085257215bc017800a801b001400986e700220154077856f0006002405484750576002e01e86510b95001600180110ade004c37383eb0009002604a801c8007004c00886e70ade00240018005805a005c01340038002002400880230ade001c009809700aa1b9c01080051012002c014831d0006260c37d897880070004008856f037a06e40338a19022a)) (q (ReplayFast.packedGroup 1 0x3d46b98001002a025c0118007000a01ac6f0400780020054011809717ae001c0018d76800f03d400f40058002030c0348055009e034c062857301ea) (ReplayFast.packedGroup 0 0x8003002a025c0118d77023e000400a80970046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26450 : (runProg 6 (evenMask 217) (s26450,get4 s26450 0) p26450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h52 h55 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6393 u18 18) u55 55) u82 82) u119 119)
  have u89 := (R (R (R (R Z6394 u18 18) u55 55) u82 82) u119 119)
  have u59 := (R (R (R (R Z6395 u18 18) u55 55) u82 82) u119 119)
  have u123 := (R (R (R (R Z6396 u18 18) u55 55) u82 82) u119 119)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1097 21),Z5079,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1897 101),Z7004,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2801,Z7770,Z2801,Z2801⟩⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,⟨(R (R Z1354 u82 82) u89 89),Z5467,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u108 Z2158 108),Z7158,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨Z1527,Z5848,Z1527,Z1527⟩,⟨Z2359,(R (R Z7312 u18 18) u82 82),Z2359,Z2359⟩,Z3277⟩,⟨⟨Z722,(R (R Z4766 u8 8) u72 72),Z722,Z722⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6871,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2537,(R (R (R (R Z7537 u18 18) u55 55) u82 82) u119 119),Z2537,Z2537⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5148,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1957,Z7035,Z1957,Z1957⟩,⟨Z2899,Z7807,Z2899,Z2899⟩⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,⟨(R u27 Z1395 27),Z5587,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2251 108),Z7187,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3175⟩,⟨⟨(R u80 Z608 80),Z4580,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1549,Z6728,Z1549,Z1549⟩,⟨Z2395,Z7353,Z2395,Z2395⟩,Z3301⟩,⟨⟨(R u80 Z804 80),(R (R Z4802 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1763,Z6905,Z1763,Z1763⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R (R (R Z7566 u18 18) u55 55) u82 82) u119 119),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5323,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2028,Z7062,Z2028,Z2028⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4280,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1430 91),Z5694,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2268 108),Z7238,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3201⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R u91 Z1586 91),Z6774,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2438,(R (R Z7390 u55 55) u119 119),Z2438,Z2438⟩,Z3326⟩,⟨⟨Z936,(R (R Z4852 u8 8) u72 72),Z936,Z936⟩,⟨Z1825,Z6929,Z1825,Z1825⟩,⟨(R u52 Z2661 52),Z7675,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4024 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,Z5415,Z1236,Z1236⟩,⟨(R u121 Z2096 121),Z7118,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121)⟩,⟨⟨Z504,Z4400,Z504,Z504⟩,⟨Z1505,Z5752,Z1505,Z1505⟩,⟨(R u101 Z2311 101),Z7269,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3260 u123 123)⟩,⟨⟨Z702,Z4712,Z702,Z702⟩,⟨(R u80 Z1640 80),Z6824,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u108 Z2472 108),(R (R Z7516 u18 18) u82 82),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3382⟩,⟨⟨Z1032,(R (R Z4900 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u108 Z1862 108),Z6976,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2764,(R (R Z7739 u55 55) u119 119),Z2764,Z2764⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1104 21),Z5090,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),Z7010,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2805,Z7775,Z2805,Z2805⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4100,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5474,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2168,(R (R Z7165 u55 55) u119 119),Z2168,Z2168⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4544,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1536,Z5854,Z1536,Z1536⟩,⟨Z2374,(R (R (R (R Z7318 u18 18) u55 55) u82 82) u119 119),Z2374,Z2374⟩,Z3281⟩,⟨⟨(R Z747 u16 16),(R (R Z4785 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,Z6882,Z1712,Z1712⟩,⟨Z2573,(R (R Z7543 u18 18) u82 82),Z2573,Z2573⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z7041,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2906 u116 116) u119 119),(R (R Z7840 u55 55) u119 119),(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4188,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1400 27),Z5593,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2255 108),(R (R Z7206 u18 18) u82 82),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3186⟩,⟨⟨Z628,Z4596,Z628,Z628⟩,⟨(R u27 Z1554 27),(R (R Z6734 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2406,Z7361,Z2406,Z2406⟩,Z3305⟩,⟨⟨(R u80 Z813 80),(R (R Z4809 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1788,Z6909,Z1788,Z1788⟩,⟨(R u52 Z2649 52),Z7647,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3980 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1208,Z5378,Z1208,Z1208⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7083 u18 18) u82 82),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2946⟩,⟨⟨Z471,Z4308,Z471,Z471⟩,⟨Z1476,Z5715,Z1476,Z1476⟩,⟨(R u108 Z2273 108),Z7251,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3206⟩,⟨⟨Z679,Z4660,Z679,Z679⟩,⟨(R u91 Z1596 91),(R (R Z6796 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7501 u18 18) u82 82),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3339⟩,⟨⟨(R u91 Z964 91),(R (R Z4858 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1834 52),(R (R Z6948 u18 18) u82 82),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2665 52),(R (R Z7685 u55 55) u119 119),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4034 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1245,Z5427,Z1245,Z1245⟩,⟨Z2112,Z7129,Z2112,Z2112⟩,(R u121 Z2979 121)⟩,⟨⟨Z509,Z4444,Z509,Z509⟩,⟨Z1509,Z5770,Z1509,Z1509⟩,⟨Z2325,Z7280,Z2325,Z2325⟩,Z3265⟩,⟨⟨Z706,Z4728,Z706,Z706⟩,⟨(R u80 Z1646 80),Z6839,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2476 80),(R (R Z7521 u18 18) u82 82),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3417⟩,⟨⟨(R Z1040 u116 116),Z4917,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1882 37),Z6982,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2776 u38 38),Z7745,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3810,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,Z5099,Z1111,Z1111⟩,⟨(R u101 Z1934 101),Z7015,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2872 52),Z7788,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4116,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5490,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2195 u44 44) u59 59),Z7176,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z3144 121)⟩,⟨⟨Z593,Z4560,Z593,Z593⟩,⟨Z1540,Z5863,Z1540,Z1540⟩,⟨Z2379,Z7335,Z2379,Z2379⟩,Z3288⟩,⟨⟨(R u80 Z754 80),(R (R Z4793 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1735 u38 38),Z6891,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z7554 u18 18) u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1156,Z5175,Z1156,Z1156⟩,⟨(R u101 Z1985 101),Z7047,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R Z2910 u116 116) u119 119),(R (R Z7852 u55 55) u119 119),(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R Z349 u72 72),Z4220,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1421 91),Z5603,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2260 108),(R (R Z7212 u18 18) u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3193⟩,⟨⟨(R Z643 u5 5),Z4612,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1565 27),(R (R Z6750 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,Z7367,Z2429,Z2429⟩,Z3311⟩,⟨⟨(R u80 Z822 80),(R (R Z4822 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1814,Z6916,Z1814,Z1814⟩,⟨(R u52 Z2653 52),Z7654,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3614⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z3996 u8 8) u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1224 u8 8),Z5388,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2059 u72 72),(R (R Z7087 u18 18) u82 82),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z2951 57)⟩,⟨⟨Z478,Z4344,Z478,Z478⟩,⟨(R Z1496 u89 89),Z5739,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u37 Z2278 37),Z7256,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3210⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1621,(R (R Z6801 u18 18) u82 82),Z1621,Z1621⟩,⟨Z2463,(R (R Z7506 u18 18) u82 82),Z2463,Z2463⟩,Z3353⟩,⟨⟨(R u91 Z977 91),(R (R Z4872 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1846 108),(R (R Z6953 u18 18) u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7695 u55 55) u119 119),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3658⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4044 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1251 u72 72),Z5436,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2144 108),Z7137,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3052⟩,⟨⟨(R u27 Z522 27),Z4464,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1513,Z5776,Z1513,Z1513⟩,⟨Z2341,(R (R Z7285 u55 55) u119 119),Z2341,Z2341⟩,Z3269⟩,⟨⟨(R u80 Z710 80),(R (R Z4753 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1651 80),(R (R Z6846 u55 55) u119 119),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z7526 u18 18) u82 82),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3436⟩,⟨⟨(R u21 Z1051 21),Z4979,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1889 101),Z6992,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2780,Z7756,Z2780,Z2780⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z5141,Z1137,Z1137⟩,⟨(R u101 Z1938 101),Z7026,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u52 Z2876 52),(R (R Z7796 u55 55) u119 119),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z295 u72 72),Z4140,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1387 91),Z5499,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z7180,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3166⟩,⟨⟨(R u80 Z603 80),Z4574,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1544,Z5872,Z1544,Z1544⟩,⟨Z2386,Z7343,Z2386,Z2386⟩,Z3295⟩,⟨⟨(R u80 Z759 80),(R (R Z4797 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1759,Z6896,Z1759,Z1759⟩,⟨(R u52 Z2597 52),(R (R (R (R Z7559 u18 18) u55 55) u82 82) u119 119),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5189,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1997 101),(R (R Z7054 u18 18) u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u1 Z411 1),Z4244,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1425 91),Z5656,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),Z7229,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3197⟩,⟨⟨Z666,Z4628,Z666,Z666⟩,⟨(R u27 Z1572 27),(R (R Z6762 u55 55) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2433,(R (R Z7375 u55 55) u119 119),Z2433,Z2433⟩,Z3315⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4836 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1819,Z6923,Z1819,Z1819⟩,⟨(R u52 Z2657 52),Z7661,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4012 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1229,Z5402,Z1229,Z1229⟩,⟨(R Z2063 u72 72),(R (R (R (R Z7093 u18 18) u55 55) u82 82) u119 119),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u57 Z2955 57)⟩,⟨⟨Z497,Z4360,Z497,Z497⟩,⟨Z1501,Z5748,Z1501,Z1501⟩,⟨(R u37 Z2296 37),Z7262,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3240⟩,⟨⟨(R u80 Z698 80),Z4692,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1630 u16 16),Z6819,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u108 Z2467 108),(R (R Z7511 u18 18) u82 82),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3375⟩,⟨⟨Z989,(R (R Z4888 u8 8) u72 72),Z989,Z989⟩,⟨(R u108 Z1853 108),(R (R Z6958 u18 18) u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R (R Z7721 u55 55) u119 119),Z2753,Z2753⟩,Z3666⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,⟨(R Z1330 u25 25),Z5452,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2154 108),Z7146,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u91 Z554 91),Z4504,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1518,Z5785,Z1518,Z1518⟩,⟨(R Z2350 u38 38),(R (R Z7308 u18 18) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3273⟩,⟨⟨Z714,(R (R Z4761 u8 8) u72 72),Z714,Z714⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6855,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2523 121),(R (R Z7531 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3443⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5058,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1893 101),(R (R Z6999 u55 55) u119 119),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2792,(R (R Z7761 u55 55) u119 119),Z2792,Z2792⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1098 21),Z5081,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1898 101),Z7006,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2802,Z7771,Z2802,Z2802⟩⟩,⟨⟨(R Z192 u72 72),Z4084,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5468,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u108 Z2159 108),Z7160,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z567,Z4532,Z567,Z567⟩,⟨Z1528,Z5849,Z1528,Z1528⟩,⟨Z2365,(R (R Z7314 u18 18) u82 82),Z2365,Z2365⟩,Z3278⟩,⟨⟨Z724,(R (R Z4767 u8 8) u72 72),Z724,Z724⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6872 u55 55) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2541,(R (R Z7538 u18 18) u82 82),Z2541,Z2541⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1145 u85 85),Z5150,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1958,(R (R Z7036 u55 55) u119 119),Z1958,Z1958⟩,⟨Z2900,Z7809,Z2900,Z2900⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4164,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),Z5588,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2252 108),(R (R Z7203 u18 18) u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3178⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4584,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1550,(R (R Z6729 u55 55) u119 119),Z1550,Z1550⟩,⟨Z2401,Z7354,Z2401,Z2401⟩,Z3302⟩,⟨⟨(R u80 Z806 80),(R (R Z4803 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1765,Z6906,Z1765,Z1765⟩,⟨(R (R (R Z2645 u116 116) u119 119) u123 123),Z7643,(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,Z5375,Z1201,Z1201⟩,⟨(R Z2032 u38 38),Z7063,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z450 65),Z4288,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z5700,Z1447,Z1447⟩,⟨(R u108 Z2269 108),Z7239,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3203⟩,⟨⟨Z676,Z4652,Z676,Z676⟩,⟨(R u91 Z1590 91),(R (R Z6777 u55 55) u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,(R (R Z7395 u55 55) u119 119),Z2443,Z2443⟩,Z3327⟩,⟨⟨(R u27 Z941 27),(R (R Z4855 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 Z1828 52),(R (R Z6930 u55 55) u119 119),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2662 52),(R (R Z7676 u55 55) u119 119),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4026 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1238,Z5416,Z1238,Z1238⟩,⟨(R u121 Z2100 121),Z7119,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z506,Z4408,Z506,Z506⟩,⟨Z1506,Z5754,Z1506,Z1506⟩,⟨(R u101 Z2316 101),(R (R Z7270 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨Z703,Z4716,Z703,Z703⟩,⟨Z1641,Z6826,Z1641,Z1641⟩,⟨(R u108 Z2473 108),(R (R Z7517 u18 18) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3384⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z4901 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1867 u116 116),Z6977,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2766,Z7740,Z2766,Z2766⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1105 21),Z5096,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1904 101),Z7011,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2859,Z7782,Z2859,Z2859⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4104,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1363 27),Z5479,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,Z7171,Z2170,Z2170⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z589 u44 44),Z4548,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1537,Z5857,Z1537,Z1537⟩,⟨Z2376,(R (R Z7319 u18 18) u82 82),Z2376,Z2376⟩,Z3282⟩,⟨⟨(R u80 Z751 80),(R (R Z4789 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1726,(R (R Z6883 u55 55) u119 119),Z1726,Z1726⟩,⟨Z2584,(R (R (R (R Z7544 u18 18) u55 55) u82 82) u119 119),Z2584,Z2584⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1150 21),Z5168,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1969 37),Z7042,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2907 u116 116) u119 119),(R (R Z7842 u55 55) u119 119),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z346,Z4196,Z346,Z346⟩,⟨(R u27 Z1401 27),Z5597,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2256 108),(R (R Z7207 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3187⟩,⟨⟨(R Z639 u5 5),Z4600,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1558 27),Z6736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2414,Z7362,Z2414,Z2414⟩,Z3306⟩,⟨⟨(R u80 Z815 80),(R (R Z4810 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1799,Z6911,Z1799,Z1799⟩,⟨(R u52 Z2650 52),Z7649,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3984 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1210,Z5379,Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7084 u18 18) u82 82),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z2947 57)⟩,⟨⟨Z472,Z4320,Z472,Z472⟩,⟨Z1483,Z5734,Z1483,Z1483⟩,⟨(R u108 Z2274 108),Z7252,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3207⟩,⟨⟨Z680,Z4664,Z680,Z680⟩,⟨(R u91 Z1597 91),(R (R Z6797 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7502 u18 18) u82 82),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3341⟩,⟨⟨(R u91 Z967 91),(R (R Z4861 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 Z1837 52),(R (R Z6949 u18 18) u82 82),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2667 52),Z7688,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4035 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1248 u72 72),Z5431,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2117,Z7131,Z2117,Z2117⟩,(R u121 Z2980 121)⟩,⟨⟨Z510,Z4448,Z510,Z510⟩,⟨Z1510,Z5772,Z1510,Z1510⟩,⟨Z2329,(R (R Z7281 u55 55) u119 119),Z2329,Z2329⟩,Z3266⟩,⟨⟨Z707,Z4732,Z707,Z707⟩,⟨(R u80 Z1648 80),Z6840,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2477 80),(R (R Z7522 u18 18) u82 82),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3432⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4955,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1883 37),Z6983,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2777 u38 38),(R (R Z7746 u55 55) u119 119),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3811,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1115,Z5100,Z1115,Z1115⟩,⟨(R u101 Z1935 101),Z7022,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2873,(R (R Z7789 u55 55) u119 119),Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4120,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z5492,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),Z7177,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z596 80),Z4564,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1541,Z5869,Z1541,Z1541⟩,⟨Z2380,Z7338,Z2380,Z2380⟩,Z3291⟩,⟨⟨(R u80 Z755 80),(R (R Z4794 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1737 u38 38),Z6892,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R (R (R Z7555 u18 18) u55 55) u82 82) u119 119),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,Z5177,Z1180,Z1180⟩,⟨(R u101 Z1986 101),Z7048,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R Z2911 u116 116)⟩,⟨⟨(R Z350 u72 72),Z4228,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1422 91),Z5615,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2261 108),(R (R (R (R Z7213 u18 18) u55 55) u82 82) u119 119),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3194⟩,⟨⟨Z645,Z4616,Z645,Z645⟩,⟨(R u27 Z1566 27),Z6754,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,(R (R Z7368 u55 55) u119 119),Z2430,Z2430⟩,Z3312⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4826 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1815,Z6920,Z1815,Z1815⟩,⟨(R u52 Z2654 52),Z7655,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R (R Z4000 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1225 u8 8),Z5399,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2060 u72 72),(R (R Z7089 u18 18) u82 82),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 Z2952 57)⟩,⟨⟨Z481,Z4348,Z481,Z481⟩,⟨(R (R Z1498 u85 85) u89 89),Z5741,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u37 Z2285 37),Z7257,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3211⟩,⟨⟨Z690,Z4680,Z690,Z690⟩,⟨(R Z1627 u16 16),(R (R Z6803 u18 18) u82 82),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2464,(R (R Z7507 u18 18) u82 82),Z2464,Z2464⟩,Z3359⟩,⟨⟨(R u91 Z980 91),(R (R Z4885 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R (R Z6954 u18 18) u82 82),Z1848,Z1848⟩,⟨(R u101 Z2732 101),Z7696,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3660⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4048 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1252 u72 72),Z5439,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2145 108),Z7139,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R u27 Z531 27),Z4468,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1514,Z5779,Z1514,Z1514⟩,⟨Z2342,(R (R Z7290 u55 55) u119 119),Z2342,Z2342⟩,Z3270⟩,⟨⟨(R u80 Z711 80),(R (R Z4756 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1652 80),Z6848,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2481 80),(R (R Z7528 u18 18) u82 82),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3437⟩,⟨⟨(R u21 Z1057 21),Z5000,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1890 101),Z6993,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,(R (R Z7757 u55 55) u119 119),Z2781,Z2781⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5144,Z1141,Z1141⟩,⟨(R u101 Z1939 101),Z7028,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2877 52),Z7803,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z296 u72 72),Z4144,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1388 91),Z5503,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),Z7182,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3172⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4575,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1545,(R (R Z6717 u18 18) u82 82),Z1545,Z1545⟩,⟨Z2388,Z7344,Z2388,Z2388⟩,Z3297⟩,⟨⟨(R u80 Z760 80),(R (R Z4798 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1760,(R (R Z6899 u55 55) u119 119),Z1760,Z1760⟩,⟨Z2636,(R (R Z7560 u18 18) u82 82),Z2636,Z2636⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5191,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1999 101),Z7058,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1427 91),Z5662,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2265 108),Z7230,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3198⟩,⟨⟨Z668,Z4632,Z668,Z668⟩,⟨(R u91 Z1580 91),(R (R Z6765 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2434,Z7383,Z2434,Z2434⟩,Z3316⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4838 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u52 Z1821 52),Z6924,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2658 52),Z7662,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4016 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1231,Z5403,Z1231,Z1231⟩,⟨Z2064,Z7108,Z2064,Z2064⟩,(R u57 Z2956 57)⟩,⟨⟨Z498,Z4368,Z498,Z498⟩,⟨Z1502,Z5749,Z1502,Z1502⟩,⟨(R u101 Z2304 101),(R (R Z7263 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3247⟩,⟨⟨(R u80 Z699 80),Z4700,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1631 u16 16),Z6820,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7512 u18 18) u82 82),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3376⟩,⟨⟨Z1006,(R (R Z4890 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u108 Z1855 108),Z6972,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2755,Z7733,Z2755,Z2755⟩,Z3668⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4068,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1331 u18 18) u25 25),Z5457,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u108 Z2155 108),Z7147,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3105⟩,⟨⟨(R u91 Z557 91),Z4512,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,Z5839,Z1519,Z1519⟩,⟨(R Z2351 u38 38),(R (R Z7309 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3274⟩,⟨⟨Z715,(R (R Z4762 u8 8) u72 72),Z715,Z715⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6857,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2525 121),(R (R Z7533 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3445⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5065,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z7000,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,(R (R Z7766 u55 55) u119 119),Z2794,Z2794⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1099 21),Z5086,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1899 101),(R (R Z7007 u55 55) u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2803,Z7773,Z2803,Z2803⟩⟩,⟨⟨(R Z193 u72 72),Z4088,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1356 u89 89),Z5469,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2161,(R (R Z7161 u55 55) u119 119),Z2161,Z2161⟩,(R u121 Z3132 121)⟩,⟨⟨Z579,Z4536,Z579,Z579⟩,⟨Z1534,Z5851,Z1534,Z1534⟩,⟨Z2367,(R (R Z7315 u18 18) u82 82),Z2367,Z2367⟩,Z3279⟩,⟨⟨Z739,(R (R Z4768 u8 8) u72 72),Z739,Z739⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6876 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2544 52),(R (R Z7540 u18 18) u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5155,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),Z7037,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2901,(R (R Z7810 u55 55) u119 119),Z2901,Z2901⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4168,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z5590,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2253 108),(R (R Z7204 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3181⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4588,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1551,Z6730,Z1551,Z1551⟩,⟨Z2403,Z7357,Z2403,Z2403⟩,Z3303⟩,⟨⟨(R u80 Z807 80),(R (R Z4806 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1773,Z6907,Z1773,Z1773⟩,⟨(R (R Z2646 u119 119) u123 123),Z7644,(R (R Z2646 u119 119) u123 123),(R (R Z2646 u119 119) u123 123)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3891,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,Z5376,Z1203,Z1203⟩,⟨(R (R Z2033 u8 8) u38 38),Z7065,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z455 u89 89),Z4292,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u21 Z1455 21),Z5711,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2271 108),Z7242,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3204⟩,⟨⟨Z677,Z4656,Z677,Z677⟩,⟨(R u91 Z1591 91),(R (R Z6794 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,Z7396,Z2449,Z2449⟩,Z3331⟩,⟨⟨(R u27 Z945 27),(R (R Z4856 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1830 52),Z6931,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2663 52),Z7679,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4028 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1240,Z5417,Z1240,Z1240⟩,⟨(R u121 Z2102 121),(R (R Z7126 u55 55) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z507,Z4432,Z507,Z507⟩,⟨Z1507,Z5757,Z1507,Z1507⟩,⟨(R u101 Z2317 101),Z7271,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨Z704,Z4720,Z704,Z704⟩,⟨(R u80 Z1642 80),(R (R Z6827 u55 55) u119 119),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z7519 u18 18) u82 82),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3385⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z4902 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1879 37),Z6979,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,Z7742,Z2771,Z2771⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1109,Z5097,Z1109,Z1109⟩,⟨(R u101 Z1932 101),Z7013,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u52 Z2870 52),Z7784,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z247,Z4108,Z247,Z247⟩,⟨(R u27 Z1365 27),Z5484,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7172 u55 55) u119 119),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4552,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1538,Z5858,Z1538,Z1538⟩,⟨Z2377,Z7333,Z2377,Z2377⟩,Z3283⟩,⟨⟨(R u80 Z752 80),(R (R Z4791 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1733 u38 38),(R (R Z6887 u18 18) u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2588 u116 116),(R (R Z7545 u18 18) u82 82),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1151 21),Z5171,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),Z7044,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2908 u116 116) u119 119),(R (R Z7846 u55 55) u119 119),(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R Z347 u72 72),Z4204,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1402 27),Z5598,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2257 108),(R (R Z7209 u18 18) u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3188⟩,⟨⟨(R Z640 u5 5),Z4604,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1559 27),Z6740,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,Z7364,Z2418,Z2418⟩,Z3308⟩,⟨⟨(R u80 Z816 80),(R (R Z4811 u8 8) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1812,Z6914,Z1812,Z1812⟩,⟨(R u52 Z2651 52),(R (R Z7650 u55 55) u119 119),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3988 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1216,Z5383,Z1216,Z1216⟩,⟨Z2054,(R (R Z7085 u18 18) u82 82),Z2054,Z2054⟩,(R u57 Z2949 57)⟩,⟨⟨Z474,Z4324,Z474,Z474⟩,⟨(R (R Z1494 u85 85) u89 89),Z5735,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2275 108),Z7254,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3208⟩,⟨⟨Z681,Z4668,Z681,Z681⟩,⟨(R u91 Z1598 91),(R (R Z6798 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7503 u18 18) u82 82),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3351⟩,⟨⟨(R u91 Z970 91),(R (R Z4862 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1840 u44 44),(R (R Z6950 u18 18) u82 82),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2700,Z7691,Z2700,Z2700⟩,Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z4036 u8 8) u72 72),Z141,Z141⟩,⟨Z1249,Z5432,Z1249,Z1249⟩,⟨Z2135,Z7134,Z2135,Z2135⟩,(R u121 Z2981 121)⟩,⟨⟨Z511,Z4456,Z511,Z511⟩,⟨Z1511,Z5774,Z1511,Z1511⟩,⟨Z2335,Z7282,Z2335,Z2335⟩,Z3267⟩,⟨⟨(R u80 Z708 80),(R (R Z4747 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1649 80),Z6842,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 Z2478 108),(R (R Z7523 u18 18) u82 82),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3433⟩,⟨⟨(R u21 Z1046 21),Z4959,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1885 37),Z6986,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),Z7747,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1135,Z5117,Z1135,Z1135⟩,⟨(R u101 Z1936 101),Z7024,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2874,Z7790,Z2874,Z2874⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4124,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1380 91),Z5493,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2198 108),Z7178,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3155⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4568,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1542,Z5870,Z1542,Z1542⟩,⟨Z2381,Z7340,Z2381,Z2381⟩,Z3292⟩,⟨⟨(R u80 Z757 80),(R (R Z4795 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1749,Z6893,Z1749,Z1749⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7556 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,Z5179,Z1182,Z1182⟩,⟨(R u101 Z1988 101),Z7050,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z352,Z4232,Z352,Z352⟩,⟨(R u91 Z1423 91),Z5648,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),(R (R Z7214 u18 18) u82 82),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3195⟩,⟨⟨Z647,Z4620,Z647,Z647⟩,⟨(R u27 Z1570 27),Z6755,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2431,Z7371,Z2431,Z2431⟩,Z3313⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4827 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1817,Z6921,Z1817,Z1817⟩,⟨(R u52 Z2655 52),Z7657,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4004 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1227 u8 8),Z5400,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2061 u72 72),(R (R Z7090 u18 18) u82 82),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z2953 57)⟩,⟨⟨Z484,Z4354,Z484,Z484⟩,⟨(R (R Z1499 u85 85) u89 89),Z5745,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u37 Z2291 37),Z7259,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z691,Z4684,Z691,Z691⟩,⟨Z1628,(R (R (R (R Z6804 u18 18) u55 55) u82 82) u119 119),Z1628,Z1628⟩,⟨(R u80 Z2465 80),(R (R Z7509 u18 18) u82 82),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3372⟩,⟨⟨(R u91 Z982 91),(R (R Z4886 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1849 108),(R (R Z6956 u18 18) u82 82),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2734 101),Z7699,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3661⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4052,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1253 u72 72),Z5441,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2147 108),Z7140,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u91 Z548 91),Z4476,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1515,Z5780,Z1515,Z1515⟩,⟨Z2345,Z7291,Z2345,Z2345⟩,Z3271⟩,⟨⟨(R u80 Z712 80),(R (R Z4757 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1654,Z6850,Z1654,Z1654⟩,⟨(R u57 Z2490 57),(R (R (R (R Z7529 u18 18) u55 55) u82 82) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3439⟩,⟨⟨(R u21 Z1060 21),Z5038,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1891 101),Z6995,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,Z7758,Z2788,Z2788⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5145,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1940 101),(R (R Z7029 u55 55) u119 119),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u52 Z2878 52),Z7805,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z297 u72 72),Z4150,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z1390 91),Z5504,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2222 u123 123),Z7185,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3173⟩,⟨⟨Z605,Z4576,Z605,Z605⟩,⟨Z1546,Z6722,Z1546,Z1546⟩,⟨Z2389,Z7347,Z2389,Z2389⟩,Z3298⟩,⟨⟨Z764,(R (R Z4800 u8 8) u72 72),Z764,Z764⟩,⟨Z1761,Z6900,Z1761,Z1761⟩,⟨(R (R (R Z2641 u116 116) u119 119) u123 123),(R (R (R (R Z7564 u18 18) u55 55) u82 82) u119 119),(R (R (R Z2641 u116 116) u119 119) u123 123),(R (R (R Z2641 u116 116) u119 119) u123 123)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5207,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2009 u119 119),Z7059,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z437 65),Z4256,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1428 91),Z5670,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2266 108),Z7235,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3199⟩,⟨⟨Z669,Z4640,Z669,Z669⟩,⟨(R u91 Z1584 91),Z6769,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2435,(R (R Z7386 u55 55) u119 119),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4845 u8 8) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1822,Z6926,Z1822,Z1822⟩,⟨(R u52 Z2659 52),Z7664,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4020 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,Z5405,Z1232,Z1232⟩,⟨(R u57 Z2067 57),Z7112,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2973 121)⟩,⟨⟨Z501,Z4384,Z501,Z501⟩,⟨Z1503,Z5750,Z1503,Z1503⟩,⟨(R u101 Z2307 101),Z7266,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3258 u119 119) u123 123)⟩,⟨⟨(R u80 Z700 80),Z4704,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1632 u16 16),Z6821,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u80 Z2470 80),(R (R Z7513 u18 18) u82 82),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3378⟩,⟨⟨(R u52 Z1008 52),(R (R Z4898 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1857,Z6973,Z1857,Z1857⟩,⟨Z2758,Z7735,Z2758,Z2758⟩,Z3670⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4072,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1345,Z5458,Z1345,Z1345⟩,⟨(R u108 Z2156 108),Z7149,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z558 91),Z4516,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1520,Z5843,Z1520,Z1520⟩,⟨(R Z2353 u38 38),(R (R Z7310 u18 18) u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3275⟩,⟨⟨Z716,(R (R Z4764 u8 8) u72 72),Z716,Z716⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6861 u55 55) u119 119),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2529 121),(R (R Z7534 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5066,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z7001,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,Z7767,Z2797,Z2797⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1103 21),Z5089,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1901 101),Z7008,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,(R (R Z7774 u55 55) u119 119),Z2804,Z2804⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4096,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5470,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2162,Z7164,Z2162,Z2162⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4540,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1535,Z5853,Z1535,Z1535⟩,⟨Z2371,(R (R Z7317 u18 18) u82 82),Z2371,Z2371⟩,Z3280⟩,⟨⟨Z744,(R (R Z4784 u8 8) u72 72),Z744,Z744⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6881 u55 55) u119 119),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2553 52),(R (R Z7541 u18 18) u82 82),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u82 82),Z5161,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1960 37),(R (R Z7039 u18 18) u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2905,(R (R Z7835 u55 55) u119 119),Z2905,Z2905⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4176,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),Z5591,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2254 108),(R (R Z7205 u18 18) u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3183⟩,⟨⟨Z621,Z4592,Z621,Z621⟩,⟨Z1552,Z6732,Z1552,Z1552⟩,⟨Z2404,(R (R Z7360 u55 55) u119 119),Z2404,Z2404⟩,Z3304⟩,⟨⟨(R u80 Z809 80),(R (R Z4807 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1787,Z6908,Z1787,Z1787⟩,⟨(R u52 Z2648 52),Z7646,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3976 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1206,Z5377,Z1206,Z1206⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7066 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z459,Z4300,Z459,Z459⟩,⟨(R Z1470 u25 25),Z5713,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2272 108),Z7249,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3205⟩,⟨⟨Z678,Z4659,Z678,Z678⟩,⟨(R u91 Z1592 91),(R (R Z6795 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7397 u55 55) u119 119),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3337⟩,⟨⟨(R u27 Z954 27),(R (R Z4857 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1831,(R (R Z6947 u18 18) u82 82),Z1831,Z1831⟩,⟨(R u52 Z2664 52),(R (R Z7680 u55 55) u119 119),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4032 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,Z5419,Z1242,Z1242⟩,⟨(R u121 Z2106 121),Z7128,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z508,Z4436,Z508,Z508⟩,⟨Z1508,Z5759,Z1508,Z1508⟩,⟨(R u101 Z2322 101),Z7278,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3264⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨(R u80 Z1644 80),(R (R Z6837 u55 55) u119 119),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2475,(R (R (R (R Z7520 u18 18) u55 55) u82 82) u119 119),Z2475,Z2475⟩,Z3390⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z4903 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1880 37),(R (R Z6980 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2774 u38 38),Z7743,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,Z5098,Z1110,Z1110⟩,⟨(R u101 Z1933 101),(R (R Z7014 u55 55) u119 119),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2871 52),(R (R Z7785 u55 55) u119 119),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4112,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1372 27),Z5488,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7174 u18 18) u82 82),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4556,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1539,Z5859,Z1539,Z1539⟩,⟨Z2378,Z7334,Z2378,Z2378⟩,Z3284⟩,⟨⟨(R u80 Z753 80),(R (R Z4792 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1734 u38 38),Z6889,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7552 u18 18) u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,Z5174,Z1154,Z1154⟩,⟨(R u37 Z1973 37),Z7045,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2909 u119 119),(R (R Z7848 u55 55) u119 119),(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R Z348 u72 72),Z4216,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1404 27),Z5602,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2258 108),(R (R Z7210 u18 18) u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3192⟩,⟨⟨(R Z642 u5 5),Z4608,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1560 27),Z6745,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,Z7365,Z2427,Z2427⟩,Z3310⟩,⟨⟨(R u80 Z819 80),(R (R Z4812 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1813,(R (R Z6915 u55 55) u119 119),Z1813,Z1813⟩,⟨(R u52 Z2652 52),Z7652,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3992 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1223,Z5384,Z1223,Z1223⟩,⟨Z2058,(R (R Z7086 u18 18) u82 82),Z2058,Z2058⟩,(R u57 Z2950 57)⟩,⟨⟨Z475,Z4336,Z475,Z475⟩,⟨(R (R Z1495 u85 85) u89 89),Z5737,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2276,(R (R Z7255 u55 55) u119 119),Z2276,Z2276⟩,Z3209⟩,⟨⟨Z688,Z4672,Z688,Z688⟩,⟨Z1606,(R (R Z6800 u18 18) u82 82),Z1606,Z1606⟩,⟨(R u108 Z2462 108),(R (R Z7504 u18 18) u82 82),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3352⟩,⟨⟨(R u91 Z971 91),(R (R Z4864 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1845,(R (R Z6951 u18 18) u82 82),Z1845,Z1845⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7694,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3656⟩⟩,⟨⟨⟨Z161,(R (R Z4040 u8 8) u72 72),Z161,Z161⟩,⟨(R Z1250 u72 72),Z5434,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2140 u44 44),(R (R Z7135 u55 55) u119 119),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),Z4460,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1512,Z5775,Z1512,Z1512⟩,⟨Z2339,Z7284,Z2339,Z2339⟩,Z3268⟩,⟨⟨(R u80 Z709 80),(R (R Z4752 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1650,Z6843,Z1650,Z1650⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z7525 u18 18) u82 82),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3434⟩,⟨⟨(R u21 Z1047 21),Z4962,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6990 u55 55) u119 119),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2779 u38 38),Z7754,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,Z5128,Z1136,Z1136⟩,⟨(R u101 Z1937 101),(R (R Z7025 u55 55) u119 119),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2875,(R (R Z7794 u55 55) u119 119),Z2875,Z2875⟩⟩,⟨⟨(R Z294 u72 72),Z4132,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1381 91),Z5495,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),Z7179,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3158⟩,⟨⟨(R u80 Z602 80),Z4572,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1543,Z5871,Z1543,Z1543⟩,⟨Z2382,(R (R Z7341 u55 55) u119 119),Z2382,Z2382⟩,Z3294⟩,⟨⟨(R u80 Z758 80),(R (R Z4796 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1752,Z6895,Z1752,Z1752⟩,⟨Z2594,(R (R Z7558 u18 18) u82 82),Z2594,Z2594⟩,Z3564⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R Z1195 u85 85),Z5188,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1995 101),(R (R Z7051 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z406,Z4240,Z406,Z406⟩,⟨(R u91 Z1424 91),Z5655,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2263 108),Z7228,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3196⟩,⟨⟨Z665,Z4624,Z665,Z665⟩,⟨(R u27 Z1571 27),Z6759,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2432,Z7372,Z2432,Z2432⟩,Z3314⟩,⟨⟨(R u80 Z826 80),(R (R Z4834 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1818,Z6922,Z1818,Z1818⟩,⟨(R u52 Z2656 52),(R (R Z7658 u55 55) u119 119),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4008 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1228,Z5401,Z1228,Z1228⟩,⟨(R Z2062 u72 72),(R (R Z7092 u18 18) u82 82),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u57 Z2954 57)⟩,⟨⟨Z492,Z4356,Z492,Z492⟩,⟨Z1500,Z5747,Z1500,Z1500⟩,⟨(R u37 Z2294 37),Z7260,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z694 u16 16),Z4688,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1629 u16 16),(R (R Z6805 u18 18) u82 82),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u108 Z2466 108),(R (R (R (R Z7510 u18 18) u55 55) u82 82) u119 119),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3373⟩,⟨⟨Z985,(R (R Z4887 u8 8) u72 72),Z985,Z985⟩,⟨Z1851,(R (R (R (R Z6957 u18 18) u55 55) u82 82) u119 119),Z1851,Z1851⟩,⟨(R (R Z2748 u85 85) u119 119),(R (R Z7703 u55 55) u119 119),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3663⟩⟩,⟨⟨⟨Z183,Z4056,Z183,Z183⟩,⟨(R (R Z1329 u18 18) u25 25),Z5443,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2150,(R (R Z7143 u55 55) u119 119),Z2150,Z2150⟩,(R u108 Z3097 108)⟩,⟨⟨(R u91 Z550 91),Z4500,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1516,Z5783,Z1516,Z1516⟩,⟨Z2348,(R (R Z7292 u55 55) u119 119),Z2348,Z2348⟩,Z3272⟩,⟨⟨(R u80 Z713 80),(R (R Z4758 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1659,(R (R Z6854 u55 55) u119 119),Z1659,Z1659⟩,⟨(R u121 Z2516 121),(R (R Z7530 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5052,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z6998,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,Z7760,Z2790,Z2790⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5147,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1941 101),(R (R Z7034 u55 55) u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2879,(R (R Z7806 u55 55) u119 119),Z2879,Z2879⟩⟩,⟨⟨Z298,Z4152,Z298,Z298⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5508,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2250 108),(R (R Z7186 u55 55) u119 119),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3174⟩,⟨⟨(R u108 Z606 108),Z4578,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1548,Z6725,Z1548,Z1548⟩,⟨Z2392,(R (R Z7351 u55 55) u119 119),Z2392,Z2392⟩,Z3299⟩,⟨⟨Z776,(R (R Z4801 u8 8) u72 72),Z776,Z776⟩,⟨Z1762,Z6901,Z1762,Z1762⟩,⟨(R (R (R Z2642 u116 116) u119 119) u123 123),(R (R Z7565 u18 18) u82 82),(R (R (R Z2642 u116 116) u119 119) u123 123),(R (R (R Z2642 u116 116) u119 119) u123 123)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u119 119),Z5273,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2011,Z7060,Z2011,Z2011⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z441 65),Z4276,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1429 91),Z5685,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2267 108),(R (R Z7236 u55 55) u119 119),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3200⟩,⟨⟨Z670,Z4644,Z670,Z670⟩,⟨(R u91 Z1585 91),Z6773,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2437,Z7389,Z2437,Z2437⟩,Z3322⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4847 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u52 Z1824 52),Z6927,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2660 52),(R (R Z7665 u55 55) u119 119),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4022 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1234,Z5409,Z1234,Z1234⟩,⟨(R u121 Z2093 121),Z7115,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z503,Z4396,Z503,Z503⟩,⟨Z1504,Z5751,Z1504,Z1504⟩,⟨(R u101 Z2310 101),Z7267,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R Z3259 u119 119) u123 123)⟩,⟨⟨(R u80 Z701 80),Z4710,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u80 Z1635 80),Z6823,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2471 80),(R (R Z7514 u18 18) u82 82),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3380⟩,⟨⟨Z1021,(R (R Z4899 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u108 Z1859 108),Z6974,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2762,Z7736,Z2762,Z2762⟩,Z3689⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4076,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1352,Z5462,Z1352,Z1352⟩,⟨(R u108 Z2157 108),(R (R Z7150 u55 55) u119 119),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z560,Z4520,Z560,Z560⟩,⟨Z1524,Z5847,Z1524,Z1524⟩,⟨(R Z2354 u38 38),(R (R Z7311 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3276⟩,⟨⟨Z717,(R (R Z4765 u8 8) u72 72),Z717,Z717⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6869,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2532 121),(R (R Z7536 u18 18) u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3447⟩,⟨⟨Z1095,Z5072,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z7003,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2800,(R (R Z7768 u55 55) u119 119),Z2800,Z2800⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26450 ok26450)
