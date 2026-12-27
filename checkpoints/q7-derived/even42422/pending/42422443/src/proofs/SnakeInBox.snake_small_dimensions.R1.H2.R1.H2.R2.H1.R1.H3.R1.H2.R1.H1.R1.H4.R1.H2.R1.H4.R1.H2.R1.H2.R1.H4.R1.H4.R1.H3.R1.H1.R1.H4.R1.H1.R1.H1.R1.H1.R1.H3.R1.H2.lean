import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32899 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3490073) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 963877534721294388) (lf 95119098552483) (lf 95119098552483)) (node (lf 57729796874311) (lf 8265042159511796252716) (lf 57729796874311) (lf 57729796874311)) (node (lf 13208337187768711561254) (lf 9445615748240659480588) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 3288604687) (lf 3375461) (lf 3288604687) (lf 3288604687)) (node (lf 97318390243469) (lf 1144024269602144328) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509879316) (lf 8486529217773582450784) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 138554371817700) (lf 8707854072781503954958) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 101715631349909) (lf 1143997877564981272) (lf 101715631349909) (lf 101715631349909)) (node (lf 516119) (lf 8264852999531353325596) (lf 516119) (lf 516119)) (node (lf 16846135515) (lf 96767761055776) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 96767761055776) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326811) (lf 864783496760524840) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 9371900838335818137628) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 127558247841886) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358887615) (lf 8191291214212866113584) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 900827140340645946) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 9298023803242437673012) (lf 1794243) (lf 1794243)) (node (lf 66527500755045) (lf 8707908114877520871436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 945840594210685075) (lf 3375481) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 131404458762415) (lf 1008923977362178134) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206549) (lf 114358605185036) (lf 134705007206549) (lf 134705007206549)) (node (lf 139654017630382) (lf 7231862348601457147924) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 8043618172539944263818) (lf 900805696709787676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983244) (lf 127554355527716) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16712114409) (lf 9445669802431304302624) (lf 16712114409) (lf 16712114409))) (node (node (lf 8191210140077751713934) (lf 1134999474403246120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 9372080982320913285148) (lf 17114325167) (lf 17114325167)) (node (lf 15101304993) (lf 8707502790911056789516) (lf 15101304993) (lf 15101304993)) (node (lf 70927023808609) (lf 8560280149878373056580) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 900825487919087680) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 9298185936127558189114) (lf 5436465223) (lf 5436465223)) (node (lf 66527500509225) (lf 8560009904213916385294) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477615) (lf 1135030260728823904) (lf 4362477615) (lf 4362477615)) (node (lf 15101255893) (lf 120955809267726) (lf 15101255893) (lf 15101255893)) (node (lf 8657936433) (lf 8191345242015231868948) (lf 8657936433) (lf 8657936433))) (node (node (lf 51129505521685) (lf 1144021518205829148) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341787) (lf 7822203199355556839452) (lf 4228341787) (lf 4228341787)) (node (lf 1135030266232520860) (lf 114361021104176) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816731) (lf 7674728330355460833316) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362346521) (lf 1135014320024813612) (lf 4362346521) (lf 4362346521)) (node (lf 9445602264933327044768) (lf 8264979106917989695528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731139264581) (lf 8117261023746805940236) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304359002337) (lf 8707908146763358076998) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 3020136461) (lf 3424599) (lf 3020136461) (lf 3020136461)) (node (lf 128104984289445) (lf 1144019867797536832) (lf 128104984289445) (lf 128104984289445)) (node (lf 1835217) (lf 9298113886230101524552) (lf 1835217) (lf 1835217)) (node (lf 1925227) (lf 8560081961807954444302) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 10671546515) (lf 10671546515)) (node (lf 105564995944616) (lf 1144040758518464614) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711950537) (lf 127553281785876) (lf 16711950537) (lf 16711950537)) (node (lf 2007251) (lf 7674638252865355120666) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682637) (lf 1026907585788018718) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389091373) (lf 9150422815860589019164) (lf 8389091373) (lf 8389091373)) (node (lf 140202699579551) (lf 120959567364166) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719069) (lf 129755526299716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1008911880453079196) (lf 1035923581135798318) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670170696942895236) (lf 8486529186987256873000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 120955675049996) (lf 130307766132901) (lf 130307766132901)) (node (lf 3416479) (lf 9445795936206219739228) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 1026927929504596020) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147973) (lf 9371846803936382615596) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777095) (lf 9445624755439914237964) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088333) (lf 3424615) (lf 5436088333) (lf 5436088333)) (node (lf 96768634421388) (lf 1008922877850550356) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916693) (lf 9150621013826612281444) (lf 14295916693) (lf 14295916693)) (node (lf 138554371768492) (lf 5903651739295679725588) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 828750302635278484) (lf 756690508633669660) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515687) (lf 9371657643955939688476) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 120957017227296) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 7674638256163890004000) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 954855489308098600) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 8412724189696705167388) (lf 4228341791) (lf 4228341791)) (node (lf 12987084341976316379168) (lf 129757942218856) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 140203773386943) (lf 8560280138883256778800) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 963877535123947578) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 9371954894725486215220) (lf 1925259) (lf 1925259)) (node (lf 7047274537) (lf 5682263785514463297550) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780697969049742) (lf 1117010364661170262) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1540282755446358086) (lf 129751768203276) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 7449976913) (lf 8560027921910960783380) (lf 7449976913) (lf 7449976913))) (node (node (lf 18143888236565) (lf 963856091493089308) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 6641602571436743295004) (lf 8120639513) (lf 8120639513)) (node (lf 105181121517887267174711324) (lf 1441840) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17249018041) (lf 9445723845626832846880) (lf 17249018041) (lf 17249018041))) (node (node (lf 35736342749213) (lf 878297596391964716) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268019740704) (lf 9371720695450234617886) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17248821457) (lf 7231790286609372577804) (lf 17248821457) (lf 17248821457)) (node (lf 70927023611969) (lf 9445732872617296904260) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 963875882702389312) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 8265042170506912530496) (lf 7449731143) (lf 7449731143)) (node (lf 136904835915977) (lf 8560027918612425900046) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230220957885309074) (lf 878287699444989976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362477609) (lf 1035953267949748324) (lf 4362477609) (lf 4362477609)) (node (lf 15101255881) (lf 130851414065166) (lf 15101255881) (lf 15101255881)) (node (lf 7047094321) (lf 8781650059574266019860) (lf 7047094321) (lf 7047094321))) (node (node (lf 1946329101) (lf 810734803673841694) (lf 1946329101) (lf 1946329101)) (node (lf 16778772667) (lf 9150368772665060474908) (lf 16778772667) (lf 16778772667)) (node (lf 69825498701911) (lf 129754184122416) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 8707800041680603316260) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357631641) (lf 878304193596047406) (lf 88521357631641) (lf 88521357631641)) (node (lf 1614019) (lf 9297996775047603634216) (lf 1614019) (lf 1614019)) (node (lf 57731139018789) (lf 6493974566855176880140) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358772929) (lf 8560280156475442823248) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 85771370446980) (lf 3195229) (lf 85771370446980) (lf 85771370446980)) (node (lf 1044931881915957412) (lf 963880280748900424) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430150867) (lf 8486511190180933402696) (lf 14430150867) (lf 14430150867)) (node (lf 16846266603) (lf 8117450176030667472910) (lf 16846266603) (lf 16846266603))) (node (node (lf 7895918115861830975622) (lf 954870333587488792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716797751741415444) (lf 1144050654123114616) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1117015867253227720) (lf 87971265249306) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 137455329886418) (lf 8560181047596826542106) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 990879889489084564) (lf 1116979578335592478) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389140533) (lf 7822320292945868685340) (lf 8389140533) (lf 8389140533)) (node (lf 1144037465621446814) (lf 140750776959046) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1153060609606975724) (lf 140751448047696) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6644080675) (lf 1135014320159031342) (lf 6644080675) (lf 6644080675)) (node (lf 98530627489893313900199942) (lf 6862999537914772619308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134706081079461) (lf 130851279847436) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 9445795942803289505896) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 1116999922052169780) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 9371954890327439704108) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 8707800028486463782924) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10035389090458612383756) (lf 3309933) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 1062946280693858444) (lf 1035944475614822484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832804037) (lf 81373255860236) (lf 14832804037) (lf 14832804037)) (node (lf 7449927727) (lf 8117261028144852451348) (lf 7449927727) (lf 7449927727))) (node (node (lf 85232590957988797898440714) (lf 783712106397941788) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 6862945485923151052828) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 130852622024736) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8707745996286051516448) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 1008898684836642856) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 8486529180390187106332) (lf 12953575611) (lf 12953575611)) (node (lf 15101321425) (lf 5460875833932270125068) (lf 15101321425) (lf 15101321425)) (node (lf 1153061708313116862) (lf 8191246189211708604484) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 6912548903) (lf 1026927929907249210) (lf 6912548903) (lf 6912548903)) (node (lf 7315529805) (lf 9150485882748046737466) (lf 7315529805) (lf 7315529805)) (node (lf 7047258185) (lf 8117234003248553295886) (lf 7047258185) (lf 7047258185))) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715618958) (lf 1144031962425442390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134471) (lf 84671925010446) (lf 14430134471) (lf 14430134471)) (node (lf 7449944113) (lf 8117450179329202356244) (lf 7449944113) (lf 7449944113))) (node (node (lf 15944730714125) (lf 1026906486276390940) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 7822194192156302082076) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 1802332) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523849851) (lf 96768029491236) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793625) (lf 900827139401121836) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288670369) (lf 9298185920734395400222) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005126304) (lf 8559955859918876213260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067553) (lf 8191291226307494019142) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 891803995751956615) (lf 3162443) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 10920940892388331929636) (lf 1026926277485690944) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712209) (lf 9371954901322555981888) (lf 1712209) (lf 1712209)) (node (lf 136904835899561) (lf 114358739402766) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1237015) (lf 878294296514854936) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 1135032459752079460) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430052505) (lf 90169885884436) (lf 14430052505) (lf 14430052505)) (node (lf 13577299093589848621104) (lf 7231844337501482516506) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 88521223397525) (lf 878307491057238046) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362559541) (lf 7084360458003596869660) (lf 4362559541) (lf 4362559541)) (node (lf 105785658228184424664186958) (lf 114362363281476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8658067565) (lf 108863462883376) (lf 8658067565) (lf 8658067565))) (node (node (lf 123705863954585) (lf 900827139535339566) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 8265042157312772997160) (lf 1613893) (lf 1613893)) (node (lf 130307766132963) (lf 8117288045344570212364) (lf 130307766132963) (lf 130307766132963)) (node (lf 141303956119745) (lf 8781650092559614853200) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 3154370575) (lf 3342685) (lf 3154370575) (lf 3154370575)) (node (lf 1417261) (lf 1026930679290298440) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 9298185943824139583560) (lf 14430134419) (lf 14430134419)) (node (lf 1941613) (lf 8560181040999756775438) (lf 1941613) (lf 1941613))) (node (node (lf 1261025489527685140) (lf 1008913529116033048) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101167217803412) (lf 6198808653873847435288) (lf 101167217803412) (lf 101167217803412)) (node (lf 1117015867253129368) (lf 107762474844186) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8121131093) (lf 9445669799132769419290) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 1144001176099864606) (lf 1302559) (lf 1302559)) (node (lf 3557138461) (lf 8486403079600620503068) (lf 3557138461) (lf 3557138461)) (node (lf 70925010329693) (lf 129756331606096) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609204256988) (lf 129757271130206) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1351717) (lf 878304193998700596) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 9297969755648862617644) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041039229092) (lf 8117360102938608271372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457297)))) (node (node (node (node (lf 1597575) (lf 3506473) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1144021519816441908) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249747652) (lf 7084387492795500675124) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1071984270166769830) (lf 8707854071681992327180) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 1135023667417153620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 1146892) (lf 14295802005) (lf 14295802005)) (node (lf 140203773452463) (lf 8117288049742616723476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 837755301926486044) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639465) (lf 7895963154052764991516) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 108862657576996) (lf 68725987057749) (lf 68725987057749)) (node (lf 1693419988130267192) (lf 8191291205416773091360) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 8191075032088930599054) (lf 1035920282600914984) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 9150620974244193681436) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 7231763265011608305676) (lf 123710025113761) (lf 123710025113761)) (node (lf 8658083965) (lf 8191291225207982391364) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 11342766215) (lf 1135009370007896122) (lf 11342766215) (lf 11342766215)) (node (lf 5167947789) (lf 9150539925943575281722) (lf 5167947789) (lf 5167947789)) (node (lf 57731139051561) (lf 8117261024846317568014) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719405) (lf 1035951068926492768) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631495) (lf 96766553096206) (lf 122609976631495) (lf 122609976631495)) (node (lf 8657936489) (lf 8781541973183208931348) (lf 8657936489) (lf 8657936489))) (node (node (lf 51129237069837) (lf 1116999920441557020) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 9297933718055750565916) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 1949806) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 7231916400593078714404) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528777241) (lf 1026927928967725100) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194036617376) (lf 9150359772062875484200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007331) (lf 84671790792716) (lf 15504007331) (lf 15504007331)) (node (lf 8658034753) (lf 9445669823322025230406) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1155211) (lf 3391829) (lf 1155211) (lf 1155211)) (node (lf 97318121824421) (lf 1116998270033264704) (lf 97318121824421) (lf 97318121824421)) (node (lf 794705) (lf 9372081002112122585152) (lf 794705) (lf 794705)) (node (lf 1117020816129425576) (lf 7305703364793423233038) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912544936) (lf 1117019160754192486) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101239449) (lf 108861583835156) (lf 15101239449) (lf 15101239449)) (node (lf 1007715) (lf 8560009910810986151962) (lf 1007715) (lf 1007715))) (node (node (lf 121506572230805) (lf 954870333990141982) (lf 121506572230805) (lf 121506572230805)) (node (lf 3959857197) (lf 7379535384781250838556) (lf 3959857197) (lf 3959857197)) (node (lf 140202833862871) (lf 129755526299716) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768237) (lf 129754184122416) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454621) (lf 1008901983371526190) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943859833552900) (lf 9298059825442386935848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497681061) (lf 6493992581253686394892) (lf 130307497681061) (lf 130307497681061)) (node (lf 1157564759124213952) (lf 9445777915210640457808) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 783713206178758790) (lf 3473761) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3020201997) (lf 1117002671837872200) (lf 3020201997) (lf 3020201997)) (node (lf 46734814781461) (lf 9298167936022699835476) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792429613) (lf 8560226076996030562318) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261038684137005076) (lf 1116976279800709144) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 134152566636692) (lf 9298185917435860516888) (lf 134152566636692) (lf 134152566636692)) (node (lf 6241869851) (lf 127553684439066) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 7231862355198526914592) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915343) (lf 810740301231980584) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658630516849915559964) (lf 8265096193911231774748) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 70925010329633) (lf 127558113624156) (lf 70925010329633) (lf 70925010329633)) (node (lf 14093889002893577273406) (lf 130857722298476) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 55528894308389) (lf 900827139937992756) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 7379562415175108132908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 7674728317161321299980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375385))))) (node (node (node (node (node (lf 286739) (lf 3522841) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 1008905281906409524) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729796874309) (lf 8412616112101741101100) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208364209916567142438) (lf 7674737324360576057356) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 5436088335) (lf 3391845) (lf 5436088335) (lf 5436088335)) (node (lf 130304007577765) (lf 963886877818667092) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308434414017740820) (lf 9298185957018279116896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 130307833233580) (lf 8707908115977032499214) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10805780629) (lf 1144021517937393688) (lf 10805780629) (lf 10805780629)) (node (lf 319511) (lf 8412426952121298173980) (lf 319511) (lf 319511)) (node (lf 14832853147) (lf 107762877497376) (lf 14832853147) (lf 14832853147)) (node (lf 16712114357) (lf 114359947362336) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 878307491728326696) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 8265105201110486532124) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 129757271130206) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304358756543) (lf 8560226095687728234544) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 954865384912748602) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 7822320306140008218676) (lf 1925315) (lf 1925315)) (node (lf 57731273498665) (lf 8781695091172493295628) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 1026938372113596502) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704470204565) (lf 120955675049996) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144045712696983726) (lf 7674584206371291693076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043618171440365453450) (lf 900827138327379996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 9297915703657241051164) (lf 8120705081) (lf 8120705081)) (node (lf 105180088500219139439820828) (lf 129753378816036) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16712114361) (lf 8191345248612301635616) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 1135014319756378152) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 7379472335485979164702) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474257) (lf 5682263784414951669772) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023808577) (lf 8707854102468317904964) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 900827140743299136) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 9150620990736868098106) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 6493992582353198022670) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117110136348821) (lf 107214463729675) (lf 117110136348821) (lf 117110136348821)) (node (lf 401455) (lf 1135030264486920288) (lf 401455) (lf 401455)) (node (lf 14430150857) (lf 122055320911886) (lf 14430150857) (lf 14430150857)) (node (lf 7315529777) (lf 8560280123490093989908) (lf 7315529777) (lf 7315529777))) (node (node (lf 2214830093) (lf 756691608145297438) (lf 2214830093) (lf 2214830093)) (node (lf 8254873627) (lf 7895990175650529263644) (lf 8254873627) (lf 8254873627)) (node (lf 1135028616763703452) (lf 120958090969136) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816699) (lf 8117450188125295378468) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509830169) (lf 1144008872681259052) (lf 6509830169) (lf 6509830169)) (node (lf 1153027619828400288) (lf 8412553059507934543912) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 55531981545509) (lf 8191048000041778364428) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304359002305) (lf 8781695123058330501190) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 81000834017453136196747268) (lf 3473751) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128105521160357) (lf 1144021520621748288) (lf 128105521160357) (lf 128105521160357)) (node (lf 15034097864) (lf 8412679177889687191624) (lf 15034097864) (lf 15034097864)) (node (lf 7449976939) (lf 8707655914397899292686) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642899) (lf 900803497686532120) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 1144040762276560998) (lf 1482805) (lf 1482805)) (node (lf 15101141145) (lf 129752305074196) (lf 15101141145) (lf 15101141145)) (node (lf 2056419) (lf 8117360110635189665818) (lf 2056419) (lf 2056419))) (node (node (lf 121506572181645) (lf 1026927928028200990) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389091357) (lf 9297996768450533867548) (lf 8389091357) (lf 8389091357)) (node (lf 1144037465621479638) (lf 122059079008326) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224653533) (lf 140750642741316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1008911880453079192) (lf 1035935128356700206) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026937276495052932) (lf 9150611973642008690728) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134705812644037) (lf 122055186694156) (lf 134705812644037) (lf 134705812644037)) (node (lf 3482023) (lf 9445777922907221852254) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 1035926879670681652) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 9298113870836938735660) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 8117504218126684389388) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219405) (lf 3457383) (lf 5436219405) (lf 5436219405)) (node (lf 129754184655012) (lf 1026937272601968724) (lf 129754184655012) (lf 129754184655012)) (node (lf 121510330785989) (lf 9298276031209849946212) (lf 121510330785989) (lf 121510330785989)) (node (lf 1957999) (lf 6493947549655459119124) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 878294296783290396) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 6346436651858344083484) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 122056528871456) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 8781442900588476366880) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 954870334661230632) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 9150593952646429409308) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 140753058660456) (lf 15101321437) (lf 15101321437)) (node (lf 1153061709118554334) (lf 8707908134668730171440) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855876) (lf 1008908580441292858) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128657491771530) (lf 9298185932829023305780) (lf 128657491771530) (lf 128657491771530)) (node (lf 66527500754985) (lf 5903624714399380570126) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410598) (lf 1117010368419266646) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1540282755446358038) (lf 130851279847436) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 7449976881) (lf 9445471637450629873684) (lf 7449976881) (lf 7449976881))) (node (node (lf 18143888236557) (lf 963877533110681628) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 6862963500321660567580) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715324264476) (lf 1605700) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16712016057) (lf 9445732852826087604256) (lf 16712016057) (lf 16712016057))) (node (node (lf 53328528793629) (lf 810742500255236140) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691323553) (lf 8412616104405159706654) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101206689) (lf 7674512144379207122956) (lf 15101206689) (lf 15101206689)) (node (lf 8658067577) (lf 8781695121958818873412) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 963877535526600768) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302181903) (lf 8486403099391829803072) (lf 5302181903) (lf 5302181903)) (node (lf 136904835915945) (lf 8707601871202370748430) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230218758660702340) (lf 711652313336627224) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362477609) (lf 1035953271707844708) (lf 4362477609) (lf 4362477609)) (node (lf 16711950551) (lf 140747018862606) (lf 16711950551) (lf 16711950551)) (node (lf 8657707057) (lf 9445732846229017837588) (lf 8657707057) (lf 8657707057))) (node (node (lf 51129237020685) (lf 878300893987373086) (lf 51129237020685) (lf 51129237020685)) (node (lf 137451705688218) (lf 9297942725255005323292) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332690001951) (lf 130853695766576) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 8560280132286187012132) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910173) (lf 864786795295408174) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 7379562412976084877352) (lf 1630403) (lf 1630403)) (node (lf 59930162274341) (lf 7231844329804901122060) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751841) (lf 9445723872015111913552) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 94567463469188) (lf 3244381) (lf 94567463469188) (lf 94567463469188)) (node (lf 1044936279962468516) (lf 1008916277022687304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698586323) (lf 9150593976835685220424) (lf 14698586323) (lf 14698586323)) (node (lf 16040943843) (lf 8560172033800502018062) (lf 16040943843) (lf 16040943843))) (node (node (lf 1253401) (lf 963853892469833752) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 1144050657881211000) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008923978503880856) (lf 90170288537626) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2007157) (lf 8781541976481743814682) (lf 2007157) (lf 2007157))) (node (node (lf 990879889489084556) (lf 1116999920575774750) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362444829) (lf 7896107269240841109532) (lf 4362444829) (lf 4362444829)) (node (lf 1144036915530088606) (lf 120960238452816) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1153060609606975708) (lf 127558113624156) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11208532131) (lf 1144009972192886830) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 7084360466799689891884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 7231916387398939181068) (lf 130307497435301) (lf 130307497435301)) (lf 3260685)))) (node (node (node (node (lf 1138823) (lf 3408169) (lf 1138823) (lf 1138823)) (node (lf 99517145063557) (lf 1135006071473012788) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035269) (lf 9150611975841031946284) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071984270166999238) (lf 8781587004781436207116) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1117009265149542484) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 84671790792716) (lf 16443482325) (lf 16443482325)) (node (lf 8523735087) (lf 8781343814799604269076) (lf 8523735087) (lf 8523735087))) (node (node (lf 87421711769747) (lf 878297595318222876) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954029718) (lf 7084306414808068325404) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332555817045) (lf 140748226822176) (lf 53332555817045) (lf 53332555817045)) (node (lf 1693423836756607080) (lf 7674737335355692335136) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 122606218043535) (lf 1008913530189774888) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 9150611967044938924060) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 5682236762817187397644) (lf 17248821471) (lf 17248821471)) (node (lf 1148555359906676926) (lf 8560181070686570725444) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 6912598055) (lf 1035935129162006586) (lf 6912598055) (lf 6912598055)) (node (lf 5436448781) (lf 8265096210403906191418) (lf 5436448781) (lf 5436448781)) (node (lf 7047258153) (lf 8559955861018387841038) (lf 7047258153) (lf 7047258153))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1071961176664227982) (lf 1144031966183538774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038151) (lf 87970459942926) (lf 14967038151) (lf 14967038151)) (node (lf 8657952849) (lf 8191237155624174780436) (lf 8657952849) (lf 8657952849))) (node (node (lf 1946378261) (lf 1026927927893983260) (lf 1946378261) (lf 1946378261)) (node (lf 12953526441) (lf 8264916049926136627228) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 1818718) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 114360215797796) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346527) (lf 1008900883859898412) (lf 4362346527) (lf 4362346527)) (node (lf 141300197695665) (lf 6862963506918730334248) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (node (lf 8658067521) (lf 8560226107782356140102) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 106507) (lf 3195211) (lf 106507) (lf 106507)) (node (lf 10920940896786378440740) (lf 1026927930309902400) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6510223433) (lf 9298185939426093072448) (lf 6510223433) (lf 6510223433)) (node (lf 128108474212521) (lf 129751902421006) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080579607) (lf 878296495538143256) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 1135032463510175844) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868569) (lf 1212436) (lf 16711868569) (lf 16711868569)) (node (lf 13577380159482652917808) (lf 7305631313796454940698) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88521223397517) (lf 900806796221415454) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362559533) (lf 8264952078723155656732) (lf 4362559533) (lf 4362559533)) (node (lf 105784551419033653416149022) (lf 120959433146436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8658067549) (lf 114361021104176) (lf 8658067549) (lf 8658067549))) (node (node (lf 123708011454623) (lf 954858787842981934) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 8412616109902717845544) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 8191075021639542636556) (lf 128108474425541) (lf 128108474425541)) (node (lf 1157564759124410592) (lf 9445732879214366670928) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 86871016292486) (lf 3162463) (lf 86871016292486) (lf 86871016292486)) (node (lf 3288703013) (lf 1035937874786959432) (lf 3288703013) (lf 3288703013)) (node (lf 14698569875) (lf 9371972920119112007752) (lf 14698569875) (lf 14698569875)) (node (lf 8389501029) (lf 9445624756539425865742) (lf 8389501029) (lf 8389501029))) (node (node (lf 10330428900450345598996) (lf 1026904287253135384) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 134152768102564) (lf 6346382606463792283672) (lf 134152768102564) (lf 134152768102564)) (node (lf 1117015867118911640) (lf 114359544709146) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131061) (lf 8191345245313766752282) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 1144021518340046878) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389042221) (lf 9150485866255372320796) (lf 8389042221) (lf 8389042221)) (node (lf 53332690051105) (lf 130855843250256) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089087) (lf 140752387571806) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 864790093830291508) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 7084387488397454164012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8707908163813707907236) (lf 8560081960708442816524) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227925)))) (node (node (node (node (lf 1204363) (lf 3522857) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 864793392365174842) (lf 125906229502117) (lf 125906229502117)) (node (lf 745549) (lf 8264979113515059462196) (lf 745549) (lf 745549)) (node (lf 1071983720075411622) (lf 9445723834631716569100) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 1144030862913814612) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416725) (lf 96766418878476) (lf 16443416725) (lf 16443416725)) (node (lf 139654017663206) (lf 8191075026037589147668) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 120409073901723) (lf 878304192388087836) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 8264898035527627112476) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 114360215797796) (lf 53332555767837) (lf 53332555767837)) (node (lf 1693423836756508728) (lf 8560226086891635212320) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 8191210140627843104918) (lf 1035935127954047016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 9298194926834138529820) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 7305550241306580729868) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 8560226106682844512324) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 15503532199) (lf 1135014320964337722) (lf 15503532199) (lf 15503532199)) (node (lf 7315628109) (lf 9298113878533520130106) (lf 7315628109) (lf 7315628109)) (node (lf 8121032777) (lf 87970459942926) (lf 8121032777) (lf 8121032777))) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 1035951072684589152) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 107761669537806) (lf 118211661586583) (lf 118211661586583)) (node (lf 7315726417) (lf 8117504222524730900500) (lf 7315726417) (lf 7315726417))) (node (node (lf 6241361947) (lf 1134992877333479452) (lf 6241361947) (lf 6241361947)) (node (lf 16711622825) (lf 9371720694350722990108) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 2097280) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 7674638258362913259556) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346525) (lf 1116987274916986924) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119024) (lf 6862972514117985091624) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772442787) (lf 7231817308207136849932) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 8560280150977884684358) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1171595) (lf 3539285) (lf 1171595) (lf 1171595)) (node (lf 128104447402149) (lf 1116999922857476160) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097864) (lf 8412670170690432434248) (lf 15034097864) (lf 15034097864)) (node (lf 1049465172316979368) (lf 7674638246268285353998) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671562903) (lf 837753102903230488) (lf 10671562903) (lf 10671562903)) (node (lf 97318457409704) (lf 1117019164512288870) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711852233) (lf 114359142055956) (lf 16711852233) (lf 16711852233)) (node (lf 1666398940121808978) (lf 8707583863400931000346) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 121506572230797) (lf 963857191004717086) (lf 121506572230797) (lf 121506572230797)) (node (lf 3959857181) (lf 7822257242551085383708) (lf 3959857181) (lf 3959857181)) (node (lf 140202833862815) (lf 130855037943876) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768221) (lf 130853695766576) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123708011454617) (lf 1008913530592428078) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276696404162) (lf 8265096200508301541416) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 125909316706469) (lf 7674584201973245181964) (lf 125909316706469) (lf 125909316706469)) (node (lf 1157564758855778496) (lf 8781713142954398154832) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2214715405) (lf 3490145) (lf 2214715405) (lf 2214715405)) (node (lf 7315234853) (lf 1135017066589290568) (lf 7315234853) (lf 7315234853)) (node (lf 51132995510293) (lf 9298185950421209350228) (lf 51132995510293) (lf 51132995510293)) (node (lf 110016824868412175078228012) (lf 8707800029585975410702) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88520954929301) (lf 1116999920173121560) (lf 88520954929301) (lf 88520954929301)) (node (lf 466983) (lf 6420178592157042720796) (lf 466983) (lf 466983)) (node (lf 6376087579) (lf 130852219371546) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 7674584212968361459744) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615255) (lf 878300894658461736) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126092673052) (lf 8412670146501176623132) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 70925010313297) (lf 129757136912476) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985967) (lf 7674728336952530599984) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528894341157) (lf 954862086377865268) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9298023798844391161900) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8117450174931155845132) (lf 1892455) (lf 1892455)) (lf 3408153))))) (node (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 1008913530995081268) (lf 125905424130211) (lf 125905424130211)) (node (lf 1477237857281687620) (lf 8486403088396713525292) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 131407277777123) (lf 8560181039900245147660) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219407) (lf 3359079) (lf 5436219407) (lf 5436219407)) (node (lf 130304007577741) (lf 963886881576763476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 9298276029010826690656) (lf 14832804051) (lf 14832804051)) (node (lf 138554371817644) (lf 8781695092272004923406) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 12416393365) (lf 711654512359882780) (lf 12416393365) (lf 12416393365)) (node (lf 1396149973103722518) (lf 9150296715071022415900) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14967070931) (lf 108862389141536) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 122056528871456) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 900812293779554344) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 9150548916650155622428) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600452128) (lf 130856782774366) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140204578824415) (lf 8707800048277673082928) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 954870335869190202) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 8486403092794760036404) (lf 1925339) (lf 1925339)) (node (lf 8121032807) (lf 9445795892225754628108) (lf 8121032807) (lf 8121032807))) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 1026938375871692886) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 122055186694156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7449976937) (lf 8117306064141126238228) (lf 7449976937) (lf 7449976937))) (node (node (lf 8043618172539877081226) (lf 954848892238331932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 9371702679952213475356) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715726983196) (lf 130852890460196) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249018089) (lf 8560280130087163756576) (lf 17249018089) (lf 17249018089))) (node (node (lf 18144022470681) (lf 1144006673658003496) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 7895981169550786134046) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 5903624713299868942348) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658083937) (lf 9445723865418042146884) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (node (lf 15503515783) (lf 954868683447631936) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 9298276008120105762874) (lf 7449747535) (lf 7449747535)) (node (lf 128108608659657) (lf 7231862345302922264590) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 6641530511650192507012) (lf 107215269134347) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703017) (lf 1144037459983581280) (lf 3288703017) (lf 3288703017)) (node (lf 16711868629) (lf 127552879132686) (lf 16711868629) (lf 16711868629)) (node (lf 8657903697) (lf 8707854076080038838292) (lf 8657903697) (lf 8657903697))) (node (node (lf 51129505521677) (lf 878294296917508126) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001528610971) (lf 8264925057125391384604) (lf 138001528610971) (lf 138001528610971)) (node (lf 1135030266232471708) (lf 122057602613296) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846250171) (lf 8560172045895129923620) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293657) (lf 1144021519279570988) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 8486340035802906968104) (lf 565315) (lf 565315)) (node (lf 59930430971973) (lf 8559982881516640485388) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358969569) (lf 9445777909713082318918) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521225897) (lf 954873081494143048) (lf 128105521225897) (lf 128105521225897)) (node (lf 1728595) (lf 9298122893429356281928) (lf 1728595) (lf 1728595)) (node (lf 16040960235) (lf 8781442890692871716878) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 10671546503) (lf 10671546503)) (node (lf 3825639445) (lf 1135043454868357240) (lf 3825639445) (lf 3825639445)) (node (lf 16711950489) (lf 130851816718356) (lf 16711950489) (lf 16711950489)) (node (lf 2056403) (lf 8191237158922709663770) (lf 2056403) (lf 2056403))) (node (node (lf 720662262378037388) (lf 1035914785042776094) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362510381) (lf 9371783744745506291740) (lf 4362510381) (lf 4362510381)) (node (lf 1008928926708973726) (lf 127556637229126) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139104664527069) (lf 127556637229126) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453062808) (lf 1116999921649516590) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630279) (lf 9298185926231953539112) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 127552744914956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 9445795937305731367006) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 1035935128759353396) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 8265105209906579554348) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608413863) (lf 8191291194421656813580) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219425) (lf 3539303) (lf 5436219425) (lf 5436219425)) (node (lf 129754184654988) (lf 1026937276360065108) (lf 129754184654988) (lf 129754184654988)) (node (lf 121510330785941) (lf 9372081032898448162936) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523735147) (lf 7231817312605183361044) (lf 8523735147) (lf 8523735147))) (node (node (lf 32437673631771) (lf 774704907143184412) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 6420223628153316507676) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 127554087092256) (lf 16846119067) (lf 16846119067)) (node (lf 16443547829) (lf 7674728328156437577760) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 963862688562855976) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 9298167905236374257692) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212113) (lf 130857722298476) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153061709118554302) (lf 8781695110963702595632) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1008913531397734458) (lf 1368103) (lf 1368103)) (node (lf 5436448837) (lf 8265006138411358617658) (lf 5436448837) (lf 5436448837)) (node (lf 57731273269289) (lf 7231790287708884205582) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071953480082833550) (lf 1135024763170685014) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1540278906820018198) (lf 140746884644876) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8657952873) (lf 122055723565076) (lf 8657952873) (lf 8657952873))) (node (node (lf 2214830107) (lf 1008892087766876188) (lf 2214830107) (lf 2214830107)) (node (lf 12416622761) (lf 7084324429206577840156) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 1622086) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410180968632) (lf 8707908125872637149216) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 2214846489) (lf 878300894926897196) (lf 2214846489) (lf 2214846489)) (node (lf 141300197744817) (lf 9150485867354883948574) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821409) (lf 8117234002149041668108) (lf 17248821409) (lf 17248821409)) (node (lf 70926889590881) (lf 9445777908613570691140) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 1008911878976176192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449862223) (lf 9150593972437638709312) (lf 7449862223) (lf 7449862223)) (node (lf 128108608430249) (lf 96766553096206) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230220957683957892) (lf 878288798956634136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 401449) (lf 1117018061242564708) (lf 401449) (lf 401449)) (node (lf 15101255833) (lf 84672327663636) (lf 15101255833) (lf 15101255833)) (node (lf 13577380159482921549904) (lf 9445777882225291624468) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 6241361941) (lf 878304192522305566) (lf 6241361941) (lf 6241361941)) (node (lf 16778748058) (lf 9371729701549977747484) (lf 16778748058) (lf 16778748058)) (node (lf 69825498701855) (lf 140749300564016) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607261) (lf 8707863092075386617892) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123705863954589) (lf 878307492130979886) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728707) (lf 8265006128515753967656) (lf 1728707) (lf 1728707)) (node (lf 107598678076773038304280644) (lf 7305631306099873546252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304224751809) (lf 8560289163674697580624) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 94568470126730) (lf 3277149) (lf 94568470126730) (lf 94568470126730)) (node (lf 1044936280432255142) (lf 1008916280780783688) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14295916691) (lf 8486529204579442917448) (lf 14295916691) (lf 14295916691)) (node (lf 16846282987) (lf 8707745986390446866446) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619768341) (lf 963877532842246168) (lf 18143619768341) (lf 18143619768341)) (node (lf 134702591025301) (lf 1144052853146370172) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867253227672) (lf 1261594) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389599349) (lf 8117504225823265783834) (lf 8389599349) (lf 8389599349))) (node (node (lf 990878240020267148) (lf 1134993976845107230) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389140525) (lf 8265042150715703230492) (lf 8389140525) (lf 8389140525)) (node (lf 1843297) (lf 122059750096976) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910172) (lf 140752253354076) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15235063971) (lf 1144021519413788718) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 7379508371979579588652) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 7305703363693911605260) (lf 134705543946405) (lf 134705543946405)) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 1135014320561684532) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 9150620983040286703660) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999206) (lf 8191345237617185357836) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060943) (lf 1117009268907638868) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832803989) (lf 87970325725196) (lf 14832803989) (lf 14832803989)) (node (lf 69826438291503) (lf 7231844334202947633172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008792731) (lf 810733704162213916) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 7379454319987958022172) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1343524) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710125199416) (lf 8560181050895361425440) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 122608365592719) (lf 1026913083346157608) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 9298185919634883772444) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 5903597691702104670220) (lf 15101321377) (lf 15101321377)) (node (lf 2105473) (lf 8781541999571487998020) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3309885) (lf 4630814725) (lf 4630814725)) (node (lf 11342766243) (lf 1116994971498381370) (lf 11342766243) (lf 11342766243)) (node (lf 6241755205) (lf 8412670162993851039802) (lf 6241755205) (lf 6241755205)) (node (lf 66527500738633) (lf 8781316789903305113614) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 1026943869671735392) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 90169483231246) (lf 14967038103) (lf 14967038103)) (node (lf 8657952817) (lf 8560172037099036901396) (lf 8657952817) (lf 8657952817))) (node (node (lf 51129237069845) (lf 1035935127148740636) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526425) (lf 8412490002516081475612) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 1900648) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 129753378816036) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509830175) (lf 1008913530458210348) (lf 6509830175) (lf 6509830175)) (node (lf 141300197695649) (lf 7379472340983537303592) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504023779) (lf 9445399575458545303564) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 8707800060372300988486) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 122891) (lf 3260747) (lf 122891) (lf 122891)) (node (lf 10920940896786848227366) (lf 1035933476740448320) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 6510223433) (lf 9298276011418640646208) (lf 6510223433) (lf 6510223433)) (node (lf 136904835670185) (lf 140747018862606) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5838675991) (lf 878297595049787416) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 1144039659006836836) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239497) (lf 96766955749396) (lf 15101239497) (lf 15101239497)) (node (lf 13577380158383141290032) (lf 7674566195271317061658) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 121506840682651) (lf 900827138461597726) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362559517) (lf 9297969746852769595420) (lf 4362559517) (lf 4362559517)) (node (lf 105785658228184424664121374) (lf 122058944790596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389501021) (lf 120958090969136) (lf 8389501021) (lf 8389501021))) (node (node (lf 106113677893785) (lf 954870335063883822) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926090784102505085681668) (lf 8486403086197690269736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425509) (lf 8560009903114404757516) (lf 128108474425509) (lf 128108474425509)) (node (lf 1157564759124410560) (lf 8707908152260916215888) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 95667109314694) (lf 3211615) (lf 95667109314694) (lf 95667109314694)) (node (lf 3288702989) (lf 1035937878545055816) (lf 3288702989) (lf 3288702989)) (node (lf 8043744303020015894674) (lf 9150620998433449492552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7315693613) (lf 8117504219226196017166) (lf 7315693613) (lf 7315693613))) (node (node (lf 1261038683667218452) (lf 1035911486507892760) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 134152768102548) (lf 8264843990133075312664) (lf 134152768102548) (lf 134152768102548)) (node (lf 1794139) (lf 120956614574106) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 8560280126788628873242) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 878296496611885096) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389042205) (lf 9298059818845317169180) (lf 8389042205) (lf 8389042205)) (node (lf 70925010329681) (lf 140751448047696) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 129757942218856) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 878307492533633076) (lf 55528357437477) (lf 55528357437477)) (node (lf 963880284776317062) (lf 7379535393577343860780) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003056068993060733092) (lf 8707655913298387664908) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277077)))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 878307492936286266) (lf 125905692565637) (lf 125905692565637)) (node (lf 876635) (lf 9297996781644673400884) (lf 876635) (lf 876635)) (node (lf 1908841) (lf 8560289126291302236172) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221927) (lf 1144030866671910996) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206597) (lf 107761535320076) (lf 134705007206597) (lf 134705007206597)) (node (lf 131407344877742) (lf 8560009907512451268628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6862900449933387776138) (lf 864776899690758172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 8412471988117571960860) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 120957285662756) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 8707800039481580060704) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843104910) (lf 1116985075893731368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 9298275991627431346204) (lf 17114325179) (lf 17114325179)) (node (lf 15101305041) (lf 8117206980551277395980) (lf 15101305041) (lf 15101305041)) (node (lf 70927023841345) (lf 8707800059272789360708) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 1144016569262653498) (lf 11745419427) (lf 11745419427)) (node (lf 6241755149) (lf 9298167921729048674362) (lf 6241755149) (lf 6241755149)) (node (lf 8121032745) (lf 7231844330904412749838) (lf 8121032745) (lf 8121032745))) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 1117015862219309152) (lf 3288719401) (lf 3288719401)) (node (lf 122609976533143) (lf 108861181181966) (lf 122609976533143) (lf 122609976533143)) (node (lf 7315726385) (lf 8191291198819703324692) (lf 7315726385) (lf 7315726385))) (node (node (lf 18143888187405) (lf 1135014318951071772) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 6862972507520915324956) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520916) (lf 107763951239216) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8117360116132747804708) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830173) (lf 1116999921515298860) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231119008) (lf 7379508369780556333096) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8634112179769926238370) (lf 7305604284502109274124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8657838145) (lf 8560289158177139441734) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1269899) (lf 3359063) (lf 1269899) (lf 1269899)) (node (lf 128104984289447) (lf 1135012668542779456) (lf 128104984289447) (lf 128104984289447)) (node (lf 15034097864) (lf 8486457146985404858440) (lf 15034097864) (lf 15034097864)) (node (lf 1117020816129196200) (lf 8117360104038119899150) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10268893319) (lf 878304192119652376) (lf 10268893319) (lf 10268893319)) (node (lf 105564995961004) (lf 1135033559263707238) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295834777) (lf 120956211920916) (lf 14295834777) (lf 14295834777)) (node (lf 2056437) (lf 120956614574106) (lf 2056437) (lf 2056437))) (node (node (lf 88521223348365) (lf 1008893187278503966) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389091381) (lf 8264979100320919928860) (lf 8389091381) (lf 8389091381)) (node (lf 140202699612375) (lf 140750642741316) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180253) (lf 114362363281476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 864779649745649816) (lf 1026916381881040942) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 954873085387358340) (lf 9298113868637915480104) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134706081112293) (lf 96766418878476) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157563659344150720) (lf 9445732885811436437596) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 3288457229) (lf 3514795) (lf 3288457229) (lf 3288457229)) (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 9298276022413756923988) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639781) (lf 8781587005880947834894) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893333) (lf 1134990678310223896) (lf 10268893333) (lf 10268893333)) (node (lf 466967) (lf 7379409283991684235292) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 90170691190816) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 8560027928508030550048) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 837761898996252712) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 9150539909450900865052) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 130856648556636) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358985951) (lf 7674737344151785357360) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 7822320301741961707564) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 8191237151226128269324) (lf 61029942616135) (lf 61029942616135)) (lf 3424537))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1026919680415924276) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 9150485875051465343020) (lf 13490512069) (lf 13490512069)) (node (lf 128108608643271) (lf 8781541968785162420236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288604685) (lf 3408231) (lf 3288604685) (lf 3288604685)) (node (lf 130303739076749) (lf 1008922874092453972) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916741) (lf 9372063005305799114848) (lf 14295916741) (lf 14295916741)) (node (lf 1135037413930598572) (lf 8781713106670514438158) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416458905) (lf 878288799225069596) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 9297870667660967264284) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 114359947362336) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 127554087092256) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 900827139132686376) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 9371909845535072895004) (lf 4228341807) (lf 4228341807)) (node (lf 12987084341976450596896) (lf 140752387571806) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 140204578824383) (lf 8781587024572645507120) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 963872584167505978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 9298167918430513791028) (lf 1794187) (lf 1794187)) (node (lf 7047274569) (lf 9445804899425009385484) (lf 7047274569) (lf 7047274569))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 1035945571368353878) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 127552744914956) (lf 1761367) (lf 1761367)) (node (lf 8657952877) (lf 8191093040436098662420) (lf 8657952877) (lf 8657952877))) (node (node (lf 1286173) (lf 954870333855924252) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 6420241642551826022428) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726917660) (lf 140748495257636) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141303956185273) (lf 8707854082677108604960) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846493) (lf 1144021519011135528) (lf 2214846493) (lf 2214846493)) (node (lf 4362477601) (lf 8264916051025648255006) (lf 4362477601) (lf 4362477601)) (node (lf 141302345474209) (lf 6493920523659648335884) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658083905) (lf 8560289157077627813956) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 7822320312737077985344) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659625) (lf 7674584203072756809742) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822122132367603810436) (lf 702645114081869848) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 401453) (lf 1144037463741677664) (lf 401453) (lf 401453)) (node (lf 14430150809) (lf 129751902421006) (lf 14430150809) (lf 14430150809)) (node (lf 8657903665) (lf 9445723839029763080212) (lf 8657903665) (lf 8657903665))) (node (node (lf 6241394717) (lf 878297595452440606) (lf 6241394717) (lf 6241394717)) (node (lf 12752216218) (lf 8412499009715336232988) (lf 12752216218) (lf 12752216218)) (node (lf 1826911) (lf 127555160834096) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 8117504231320823922724) (lf 16846119099) (lf 16846119099))) (node (node (lf 6510092321) (lf 878300895061114926) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 9150422822457658785832) (lf 581699) (lf 581699)) (node (lf 59930430971941) (lf 87970325725196) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969537) (lf 8191345275000580702288) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 774704907278172292) (lf 3178845) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 828759099802173604) (lf 954873085252239432) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839167571) (lf 8412724213885960978504) (lf 5839167571) (lf 5839167571)) (node (lf 15906726115) (lf 7674728318260832927758) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429708439) (lf 954846693215076376) (lf 14429708439) (lf 14429708439)) (node (lf 3557072917) (lf 1135043458626453624) (lf 3557072917) (lf 3557072917)) (node (lf 16711753881) (lf 140747421515796) (lf 16711753881) (lf 16711753881)) (node (lf 1859795) (lf 8560172040397571784730) (lf 1859795) (lf 1859795))) (node (node (lf 8117288054694580748428) (lf 1035935127282958366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362510365) (lf 9298023790048298139676) (lf 4362510365) (lf 4362510365)) (node (lf 1144037465621479582) (lf 129755660517446) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872513900345131228) (lf 129756331606096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2617548835) (lf 1135002772938129454) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 9150620980841263448104) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081079493) (lf 129751768203276) (lf 134706081079493) (lf 134706081079493)) (node (lf 3547567) (lf 8781713156148537688168) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 1116991672963498036) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012103) (lf 9371909854331165917228) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526599) (lf 8560226075896518934540) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1225023082331226124) (lf 3244397) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 129753983254668) (lf 1035944471856726100) (lf 129753983254668) (lf 129753983254668)) (node (lf 117112149942421) (lf 78074720927756) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735143) (lf 7674539170375017906196) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590831888008332066826) (lf 878296495806578716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 6641584557038233780252) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 129753110380576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443416757) (lf 8191237162221244547104) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 963877533915988008) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 9371954881531346681884) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212065) (lf 140753327095916) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153061709118423230) (lf 8781713125362212110384) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 3154452519) (lf 1026922978950807610) (lf 3154452519) (lf 3154452519)) (node (lf 6241787981) (lf 9298023806540972556346) (lf 6241787981) (lf 6241787981)) (node (lf 8121032805) (lf 7674512145478718750734) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176731410574) (lf 1135024766928781398) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038163) (lf 81373390077966) (lf 14967038163) (lf 14967038163)) (node (lf 7449944145) (lf 8117360107336654782484) (lf 7449944145) (lf 7449944145))) (node (node (lf 51129505521691) (lf 1008913529384468508) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 7379472334386467536924) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977949) (lf 1704016) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 8781713116566119088160) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749209) (lf 878304193461829676) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 9298059819944828796958) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 8191020978444014092300) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889590849) (lf 9445795923012080205892) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678582308) (lf 1008913531800387648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7449731087) (lf 9298167925027583557696) (lf 7449731087) (lf 7449731087)) (node (lf 136904835899593) (lf 107761669537806) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957885309060) (lf 756688309610414104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 532529) (lf 1117018065000661092) (lf 532529) (lf 532529)) (node (lf 16711868617) (lf 87970862596116) (lf 16711868617) (lf 16711868617)) (node (lf 13577380159482921549872) (lf 87971265249306) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 6241361933) (lf 864777999202385950) (lf 6241361933) (lf 6241361933)) (node (lf 137451705688218) (lf 6862999529118679597084) (lf 137451705688218) (lf 137451705688218)) (node (lf 69825364418591) (lf 108864805060676) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492573) (lf 9445795905419894161444) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677910169) (lf 900815592314437678) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 7822320299542938452008) (lf 1859779) (lf 1859779)) (node (lf 107598678076773038304280612) (lf 7674566187574735667212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224555201) (lf 8707863116264642429008) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1171471) (lf 3293533) (lf 1171471) (lf 1171471)) (node (lf 1044936280432255140) (lf 1026930675532202056) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (node (lf 1126030764565946594) (lf 7674737325460087685134) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 31338296188949) (lf 1008889888743620632) (lf 31338296188949) (lf 31338296188949)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117010369560772760) (lf 96767358402586) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8121131109) (lf 8191291202118238208026) (lf 8121131109) (lf 8121131109))) (node (node (lf 990879889489035404) (lf 1135014319085289502) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389140509) (lf 8412616103305648078876) (lf 8389140509) (lf 8389140509)) (node (lf 53332690051153) (lf 127557308317776) (lf 53332690051153) (lf 53332690051153)) (node (lf 1139548161054703836) (lf 127558247841886) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 124255955353763) (lf 837768496066019380) (lf 124255955353763) (lf 124255955353763)) (node (lf 127007083520135) (lf 8264952087519248678956) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041039229124) (lf 7674638245168773726220) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440913)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 125905424130181) (lf 1144013270727770164) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638077641) (lf 9298185929530488422446) (lf 15638077641) (lf 15638077641)) (node (lf 1044962122311188646) (lf 8560280119092047478796) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (node (lf 11142328850567662002214) (lf 1135023663659057236) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443416773) (lf 90169349013516) (lf 16443416773) (lf 16443416773)) (node (lf 131407411994799) (lf 7674566191972782178324) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 7822176177757792567324) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767885) (lf 107763145932836) (lf 53332555767885) (lf 53332555767885)) (node (lf 1693423836756607032) (lf 8117504229121800667168) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 7010483411371519295630) (lf 1026927928699289640) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 9371972895929856196636) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 78074720927756) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023841401) (lf 8117504248913009967172) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 11745435815) (lf 1116999922454822970) (lf 11745435815) (lf 11745435815)) (node (lf 7315497029) (lf 8486457139288823463994) (lf 7315497029) (lf 7315497029)) (node (lf 66527500738601) (lf 6493947546356924235790) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516339626131) (lf 3359103) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941189365801) (lf 1026943873429831776) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430036119) (lf 1163278) (lf 14430036119) (lf 14430036119)) (node (lf 7449747505) (lf 8781532965983954173972) (lf 7449747505) (lf 7449747505))) (node (node (lf 1946378253) (lf 1116978478823964700) (lf 1946378253) (lf 1946378253)) (node (lf 16711688377) (lf 9150359765465805717532) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 1933420) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114833147) (lf 130852890460196) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830105) (lf 1026915282369413164) (lf 2214830105) (lf 2214830105)) (node (lf 141300197630113) (lf 8486276985408123666472) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 5903651734897633214476) (lf 15772475619) (lf 15772475619)) (node (lf 8658034785) (lf 8781587036667273412678) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 221195) (lf 3375445) (lf 221195) (lf 221195)) (node (lf 10920940896786848227364) (lf 1035935129564659776) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 663625) (lf 9372062987713613070400) (lf 663625) (lf 663625)) (node (lf 1117020816129425608) (lf 7231916388498450808846) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5838725143) (lf 810731505138958360) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 1144039662764933220) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950549) (lf 107762072190996) (lf 16711950549) (lf 16711950549)) (node (lf 1007733) (lf 8117288053041151606810) (lf 1007733) (lf 1007733))) (node (node (lf 86322065875085) (lf 954849991749959710) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389140539) (lf 7084387479601361141788) (lf 8389140539) (lf 8389140539)) (node (lf 140202833862875) (lf 127556503011396) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658419804) (lf 122057602613296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 123705863938201) (lf 963877534318641198) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926681079912863791333380) (lf 9150485872852442087464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681093) (lf 8707583855704349605900) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482770506747171569856) (lf 8781695128555888640080) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 95668115988618) (lf 3318163) (lf 95668115988618) (lf 95668115988618)) (node (lf 7315267629) (lf 1117002668079775816) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 8389500973) (lf 8191291195521168441358) (lf 8389500973) (lf 8389500973))) (node (node (lf 1261038684137005078) (lf 1035935126880305176) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1098979476296204436) (lf 9150395792063801491480) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376104027) (lf 122056126218266) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 8707854079378573721626) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165839) (lf 878297596123529256) (lf 52229017165839) (lf 52229017165839)) (node (lf 8388976669) (lf 9371846795140289593372) (lf 8388976669) (lf 8388976669)) (node (lf 53332689952801) (lf 122060555403356) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093889002893577404478) (lf 140753058660456) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 29139809902597) (lf 900818890849321012) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035937878814244998) (lf 9297996777246626889772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074083391570215076) (lf 8781442889593360089100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326229)))) (node (node (node (node (lf 1597579) (lf 3440943) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 900822189384204346) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855844362) (lf 8265006135112823734324) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 7047274597) (lf 9445732841830971326476) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 1008923973604081750) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330671253) (lf 108861046964236) (lf 121510330671253) (lf 121510330671253)) (node (lf 139654017663150) (lf 8781370836397368541204) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 8043492070650799079562) (lf 878307490923020316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 8486258964412544385052) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 122056797306916) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018101) (lf 8781587015776552484896) (lf 17249018101) (lf 17249018101))) (node (node (lf 8191210140627843072142) (lf 1116999921246863400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 9372062967922403770396) (lf 12819226783) (lf 12819226783)) (node (lf 17248821469) (lf 8559928838321111941132) (lf 17248821469) (lf 17248821469)) (node (lf 8658083961) (lf 8781587035567761784900) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 1144021520219095098) (lf 15503515811) (lf 15503515811)) (node (lf 7315496973) (lf 9150611983537613340730) (lf 7315496973) (lf 7315496973)) (node (lf 7047028777) (lf 7674566188674247294990) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719401) (lf 1117015865977405536) (lf 3288719401) (lf 3288719401)) (node (lf 999917328870719638) (lf 114358739402766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8657936465) (lf 8560226080294565445652) (lf 8657936465) (lf 8657936465))) (node (node (lf 2214830101) (lf 1144000076588236828) (lf 2214830101) (lf 2214830101)) (node (lf 9150449853405299277976) (lf 7379481341585722294300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008927827197329564) (lf 108863462883376) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816747) (lf 8781442902787499622436) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293661) (lf 1135001673426501676) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231053472) (lf 7822257249148155150376) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 8781650087062056714310) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 101716705222821) (lf 1135014321366990912) (lf 101716705222821) (lf 101716705222821)) (node (lf 1712328) (lf 9150539933640156676168) (lf 1712328) (lf 1712328)) (node (lf 1117020815994978472) (lf 8191147080333092323342) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14429659287) (lf 864774700667502616) (lf 14429659287) (lf 14429659287)) (node (lf 105564995961000) (lf 1135033563021803622) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711852185) (lf 122055723565076) (lf 16711852185) (lf 16711852185)) (node (lf 2007267) (lf 127553684439066) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682645) (lf 1008913529518686238) (lf 121506840682645) (lf 121506840682645)) (node (lf 3959791645) (lf 8412553052910864777244) (lf 3959791645) (lf 3959791645)) (node (lf 122610245099679) (lf 114362497499206) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719085) (lf 127556503011396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008894837821505688) (lf 1026927929101942830) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026930679425286276) (lf 9298167911833444024360) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 108861046964236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227907) (lf 9445777921807710224476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5435940877) (lf 3539297) (lf 5435940877) (lf 5435940877)) (node (lf 7315234829) (lf 1144024265844047944) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509879364) (lf 9298185951520720978006) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104127590573) (lf 8560280120191559106574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780631) (lf 1135014318682636312) (lf 10805780631) (lf 10805780631)) (node (lf 516135) (lf 7895918118056491204636) (lf 516135) (lf 516135)) (node (lf 14832853203) (lf 1310752) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 8707601881097975398432) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 878304193193394216) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 9298113862040845713436) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 140752253354076) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887647) (lf 8117504237917893689392) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044227608580) (lf 963869285632622644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 57729259987013) (lf 7896107278036934131756) (lf 57729259987013) (lf 57729259987013)) (node (lf 13208364209916567371814) (lf 8560172032700990390284) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p32899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c3c890b90625430e15a88ef15722ad454f8325216f08c406a90b703464306192825501ee42fe40b88990ffd42de118909d04aa1acc40d8fed0fce223285ad0ad21321f8c84290b7216a42f653590bb88ae34ba85ad0bb0e6e42d469750bb8e560e5c3c7878d21761164214869d20da0a74189909d2173006c00984b5217142ee1cb878f0f1a1c8439586050c160ef400d80130dd20c4c25790b9830a03a285bcabd09e213cc32e865f0f621c2c23485b515ca42be39b86e8a15b42643f190ad072e139c2688abd20661ec43c7873715c942b684287e321320cd41cb8427215a134c26f90330f221e3c39b853d215e182c321831301fe427421486810016007c1ee86bf216a35645358a8707a62ad2857d0af216a115c53550b58f62114c53d50af8026007c1fa8d5f1ada35ac2b88a9f15720f9c5355033884e017402d801f003a004c00585652066073c0cb50ad803e0074009800b157a197432f87b10b6a2b9439b87050f1e1e34374860b095e40cc18950998fc6421484c84e303b61394853d0ad14ed42663f1908500b6016484c90a70ab642bc47c8969216742740d68c95216301fc65950afa1320e5c39583bca15b115c84e50a780b642641cb805d033a429c02e805b11f225a40d68d0b196605e46745099872e16540e981d90f1e1d0c39b9099214e24dc1b18a34a14f1e44214801b00261cac26580e90626182c34e90a920d9426600d800b15ca23f44b6893b09ae031c54b908f814e42aa3f1c429084e007c00d908f213216543f184e10992135452c84750f662b9439b878f0f160e841ce869d0c0a28d437490a58e120d4450747e3a10a423c84c90a50b2a168430e801f0026002c853872109ae132c1ee83f520da1f8c52087b3212629ea3f1c2b50346016482f90ad0f66237c5228a49064a035423380f70ff21ffc3f487e310ba205c256825507ce08bc52a89cb0d320e843c850ad80b60b7c1d090930f222ab434c906307ce2b72855c05d00b632bc66f8179199942a61d08791053a0c4a853ca590cbe0b2c3d98ae50e6e1c143c78767074219fc16c8d28a14b168402e8059003e004c00584e303ae139426c84cd14ee0fd449b83dd08ae417c851ccf3027235aa84cd091211e4214836909905bd4286005801f07be2a1c55a8a0314d60f4c0fc8d16a133425439b87210e56109c1d0878d0f1e0a74849909909a6137c2b281c90a7d42660f181850625423e84290990742423c84890950e6e1e34345869921420b2c30e90a10f7a0c7c55c8231213a095422b881114d61fa432788851fda2ad2850ca4d213f116484ec05b00b2341c65f807b1941423e84c908520da4274395872109ca132c270908f0ab6427c46f8a41129e115c0d68d06a13f1ecc2c5855b212625b447e8a7b035e115c683509d874229643d98ae50e6e1e343c786990b16196484dc7052125426684282df20d9425e6a08d3f07fa34f284ad0950f7a1ec452e5095949a1ecc56050938e6e1daa848ca590f7a2af2847c05d00b6006c00983a10f22067414e908d81d20c4a845ce89028a368a097d08b1b4a04bc6d6508b827204ac74c508780ba01646669087199d42261f38eb8a10f04ac6485085882e117a841c7e51001420668d83fd1a2d41fe5729057146941f62b081a0a0d32b344ce801d0016089483489baa0f71d0c37450799a5e34ac83bc3fd1a5926ae4d581f503e6281a4d5c9b703f226aa83ac4551a5d41ce02c801d00160a34112506f91de23f43da88de9bbb2a8c1e98a8284fb3d6413e8ddca0db016c02c906d20e6022c837507380b6016465c907180fe326a837c085191d41b602d8059197e41ae650807d1a8141a60fa8d14a0cf22e442e50658e6e1e32157c2af1931393e1fe8e4ea0c7357c830c07f19790abe1578d14a0bf328464e83fd193d0abe13e8d36855b0ab418682aea0bb1684081815f03c9416e0f582468feb224c3fa50598a06047a3b8c17f02f60c4a3b6c7710dba1db282bc73d069917e6382876f0dc617c22f9c7070edd0f0e2f986df0bf10efe1e18307077d4156183830d04d5414e0b0803b00d1414638585eea09f1f24826c3970f1d412e19c826ca09305748225047817a411602c803700d1410e1d983ad0625410625983f480d70164143803900d5223e4478843913e210a81fc33304da40f618683ba82c700dc0b18068905f00ec1ef481f85320c1440f88a7105d0fde1e583f6a077016401d806aa0732ba455e87a914b140de199833903c540d6140806a90432264410426f84761862134c269061209ba819c0db01b215942138026a063016c03a502f848640b62da8614a0570ce4801502980b201aa813c32b0779409629390238fd64086449886ca03f0f1421b85cb006a0f5a80ec7050dd1406e332842aa03300d41e283d703fa405e423880f90ee203a80ac5050dd1404e1cf8312a0231994341500f8a1210aa806c3350781212e457884aa01722e4415500587461cdc802500985061a0a402c8af100921ee43e887aa00f119c25550058ab61f043c7500384760c4a800c39d1fff1d0c1a54ffd840a085c0134ffb8d323fe6121861a9fef1a4411982969feb187c3198be69fe708ec30a40df897e037c27945cf8c3e16cc2e74c818c5e18946404ff184ca09741894fef809a0fe27f6c5b30bfd3fae100820f004d2bde18b832115ed) (ReplayFast.packedGroup 6 0x3a9244dc7e911361b6a465c85d200d1ea683387f8869f236c253801f1196136c270833d066e267418c87e300262a7c1fc9095154e0c24183831900ba03548688a872186431450f87a901ee2a6c3fc87370fd20d3c4158a2306fe0c12868c0d500ba119c37d80a901ea1fe43fd87e90fc2217442c900709020d442b88347145542565228a4d11be119c37d80a901aa03d43fc87fb0fd21f8442e8859200e15c42404a9f9196136c270833d0e460cdc184899d05c61f8c84a8a9ea14343343fd5095803a002c86785b5080e17d42f782210cfe425254fc00b05c600741138a9f21421ef455a50a183f2418e3198d20953f006c00582e30196291446f8a51015207e466848cb866e0c2417188db094e26743f1801f003a004c00583f51196135c831862d214229548678227153e2942850c013003e0fd418490a0a19f16d430b50a1803e002c22d87bd0c7e2ae46b28d6f0c2e0ff42da83df1aad418e52087bd14d518b631683e71ac9232e46d84a70026007c1fa800b067a0cdc4ce82e30fc6006c06584eb07ba428446f88e711c6432c83188caa19b22d4413506380ba016486690ab0156231c83185a102d9418e02e805b00b2059c2ce905f0366418c84e84011a19433602e80590b1616540b388c70156421a865c30b060e017402d81970b2a0682850c00b003e0f74253801307ea0c24183831901aa428452290c3218a03dc3fc87e910560c141c2837f07062a6c51189570ab643263a1878ea18b0c2c183805d00b6068c0d7819712ad430e118822f151e274c30c86990f4e2a6a850c4a70026007c1fa8319015241a485050bd8fd220ac18250a181aa0c2c183805d00b603d46578ccd0ff21fa442e90070a8e05e40d0895293ff02a483448db8fc627fc46d872c944f20ec40ac8a71029221645c8884943f2a5c3da8a4493ff26743f184270dfe1bf43808703143e27ec4ff8a071426133c26589f7140614f431c85191af1287e00e870300161bfc11387010dfa26743f184270036287c26784cb09a614f406590a1144e3d2e5458a65153f07e431c8d20944f289c0fc88f315a202a428c8cdc944f259447988fd11c6146431c8f4a943f1bf44ce8aad143e1ec454f4a1f8dfe2a8c0fc870115060074381800b044e006c27280cb11d625960548cd091b70cdc46d84c509ae29243de8a9e91b7259419b88db1506291426587bd150d2596198833713e627fc26587bd1405236e19b88db14920d4451348db8fc6267485e80a90036002c198833d01960cdc26788db148218fc67048db8016004c19e84cf09961f8c4ce88db217a02a400d833101960c2c184830700ba016c00f90c30dc6185c82081a10f7a42ac4ae48db91b6006c0058331067a032c185830700ba016c50f81a112c9430e183805d069e132c86190c5218f1e9c56250c58f520d4451e50c3860e002c26784cb06621c8c4ce801d0f1e12bc37485b5044e1ef485050bd867a0cdc46f88eb09962a9e3de88ee91b7006c0058331067a032c19b830700ba42f41a888db144f0c1c02e8a27069e1d0c39e8ab10f3a2ab24b2c8f512ca02a48554a1f8036002c198833d0196007c50f88f5154e02a426784b307ba29cc834cce119ae0ffc66c4a1f8036002c198833d01960cdc183805d217a0d4483488db8996287c46d906f0e7a0d3a50fc0a9143d41a61858307084e017402d8a27069e1d0c2b1856b0b2a065a50fc30700ba133c265906914d6287c3d4834f0e8629fa85ec33d066e292446f84cf01522904834c62d19c126763f190691339402e182900b0ff142ee3fe88a7107541a685d9069132142ee3de87b11302268419b90b78dfa1cb2834c0130016007c26b84cb09c20f744c2845f07ea266622b8d5110f3357c1ff8d6e8fc7007c009800b0c3a1f8c4ce872120d242dc467887909ae132c270898907ba26344c2845f07ea115c6a88d5f07a60f9c4ca8643133121e6230899120da1ef43d881c308b20ad44c089a1072e1cdc3c7878d0a8e1a2c3b587690a2219c42c286d110f2225e44c8896a16f139426989910f7a1ec44c089a1214f0e5c39b908fa0661e3a834c9a50f4a264427089851357117c85d47e38036002c84287e3211e2ba43d287a7157a296485388f9217629dc26a8a9320d242dc2ca81d303b225a44d58936a16f016484e86b31a2141a683684290d3e1a6c169864520d1344668880891955429e27181db214d423e84790b721731ef43d28a60a16f187400f800b216e0b2c3d38ac509ca135c26584e112020f7454d8ab114fe070406a84572182354411883d315c2190c56a50b7803e004c0058a4d09ae132c27083dd148a29241fa8a4108ae35446af83d307ce29443218a54a11f423c27284e7216a1e9485e50b5a17629fa847d08f20d9426649f89c306be28f2847d08f12021e9447784e12176238a847c2b50e56187485d909f211e132c2708a6901aa426484e86b3077a10a402d8393072a1a7c4e78953215b01c46645099856a006c00981a30756074c86080e9045a0c4a847c3250c3a29ac324864f099e2ae455a90b7153d26ae063908e8fc7421483690b5215a42643f1908513562af484fc4591a5d26ae30e872b0e42192432784db099e430c84f8397084e007400d8013001642e416982251356072c2b280e9215126ae00d800b018e0bdc4d58d14a17310a400e80130d3a)) (q (ReplayFast.packedGroup 6 0x14f427183dc83730b8c229819d0a722af44ce8825141e06ac02e805902ca415c0828a3506a229641de839720fd06ae02e85a1157a06ac0ea8a590f6a2b9482b8351146906ae2d08abd00ba23e40d580a9152614ec0dc41ab8b422af402e81ab03732b943cd87b515d229641cb834706ba28d20d5c8f90b42068c18c805d00b214ec82b8a9309da28d437d903912d2034c07987fb0fc2209c174835903e207e44dd8acd0cfe0a3a0cec45305c620942138937035606742d08541141e017476041ab8036002c24a80cc833b0b8c49b8453104a283c3f1805d00b6232c0ce8491153e2af40dc81ab037e23e44b48a5901b63a961ca8196953f007c00984d909aa130447c8a7707ea0294834419d926e109c02e805b0a7e162c0cc81a712d106660cc830f0339232e1718453104a1f8c5078937119601747448059026e3692465c05d00b2007c00980ab014a2a4c47c8491098e13741fa8a77119604c46e68dd507fe372a465ced91da20ffc769445385c62094507805d00b2114c4658ea502ce24dc09780a511f2136455e8a9f14f729ec0a581351b6d2a7e02e80590afe3d0a097c05d00b204bc54f4ea588a6017402c816b05c6209422988cb1d4a283c02e89371d83415c1ad8a349d4b006c0058ae5107a031426c87b11579232e22982e3104a283c02e80590036002c54988cb154e05ac0664aa780ba01640b3893701563a9454f48cb85c6114c4ce87e314ee18fc02d80591a1a331403d8ca688a72094171899d0fc6232c55e8aa71d82134453b863f08b6114c6b74ec1954e0b8c41288cb21222aa40818abd084e07540e7893712d21594760854b0a3615ec54984dd08ba35b2553c2e3104a232c55e8427154e24dc83a8aa92122072c4b485650a9635dc2bd84611ad941d6171882511962a9c49b8abd00ba016400d800b02da032c2618a7708ba41d2845cabd20ff1e945745039839640e4445c3a31115232e50788cb20df24dc553ca0f00ba0dd41ad907e919701740ec8a5906a20da483f482585c6017402c8aa7126e232c0b688cb05c62a9c49b8825084e3aa42d0853d0e120bd419590909d53017402c816491970b8c5538937119629dc4128a93133a028c05d88f9064a3aa4288815f20de132429c8aa915ca119c06a86f7090221643f087fb01e941be8488f4b957a109c19583bd072e0e54574856712d215340d88f049d5326741718aa7126e232c53b88250fc620f47548f4b039641ba83ec7090ed541be8378ae50ea634c2837c969157a109c384876b0e6e2ba42b3854d1a653d2e55e8a5920721ed45728f458e12424a754c1a3017623e419280a31526017400f800b099216ac0e681d9155225a452c846701aa03e43fc87e910ba401c256854f07ca2ba420c900107c628d4386835721262b9241ec05d00b205aa3f3c7e710792a9e17188cb14ee2094549842700ba016400d800b024e2a9c063810309c62af429f851b19ea328c0958d08954f049c17188cb14ee2094549842700b60164553853f0b3a168427188f9014e3aa409b8dab1b4a020c6c84ea980ba016474481431b452a9e17188cb14ee2094549805d00b23aa45534f43827a04a46e04a9f80ba016454f4ea580ba01647524ea985c6232c53b88251526016c02c8ea90a362af427185ab11f2029c6578c9100fe336a754c2e3119629dc4128a931d5223e427184d11d82073c8484ec195522af4213805d00b225a42b2854b1d823bcc0988e149d53029c66e4aa7954e3a9628d8abd09c623e4053812f825e422a553c05d00b229ec0de8abd09c623e40538a9f825e3a4253dc05d00b2374474c81311dad232e3f188cb133929ae67c8ca702563432465c63f1a691ff645387fc904b0b8c4ce87e30e1e209426a8a7711960cac17a8495018624dc31f89fe943f0e441a349ff80ba01644b2ccf9194e04e46bc48db8a6a1daa465c2e3104a1c3c52c88cb0f4e2ba2465c2e314b21ecc57285352125209617188249117017402d80e720f9209655e870f0f621e948488ae515d20cac39b82f5092a1daa2e0c0a301e50b8e3f182e3069e170438084d70e5a222c50145c18fc60b8c46d899d0b820d3c50188250e5a222e19b87bd13e5209637e87b1142518b644c888a8b830d3c4fd84a7003e004c00584e107ea0f744fb862d141618e42e08a068c731bfc86783090e59170631c83d31aad0d3e38183310e590b8e46d84a7133a1f8c00f801d0036004c00582e3069e1cb437f870107c6089c2e084e509c2032c1fa8f4b104a23cc4ff8a6e904b07e47a1896511c5170600e82e300161f8c1a7872d0dfe089c38086fd0dd6267446d85c1104a1ec454b48258fc6267446d834f0e5a1bac37f86fd0e020074171800b044e170450f801f07c61b7441287b115a12096213853d094e07e47a1882509ce29ec3cd8a7f072e423a412c1f906320b8c00d800b019620943d888fc904b035405482e91d4a20942b8874d8fd2232a2e0c4270a7a007c00583e306320b8c00d8a87156a2b0423381f91e8629ac27380cb11de02a41748ea51d523a84412874d0b82226a50fca9f143e0da45604a1f953e007c00583e306321ed450f8ad103f22a9c83784e714f63d0e31c83d31e892a9e06a80a9038a0ba485080f2953f109c29e801f00160f8c171801b148a29345288a5d03f214647a183d31482139c065906f0152) (ReplayFast.packedGroup 6 0x364c6de8dbf1b7605dc752c3fd12a53a2655c805d027a33a255cc5a100ba016452e8a7b994604d46494a5d829604c467a4949834a13640ce894903b626723d7c93b0f5e24724a4c4270a862a7c41ec0a300ba016453d805d00b225220d8c05d00b2421c6668c910b4204e466e41a5833a06c40d2883d0f562bb2467c9ef01e920f63cf819c834b06c40ce81a50f3e2402400c0ab0fcb069c4b641ab8a72076441e41a5833a0ca446781ab0036002c3f288011d36069405180c5018e03d419584c1077a0e5455c41a58356233c0ce83290fca200474d805d00b63d0c0d280f501a2034c8438ea5120906960d588cf033a0ca43f288011d3606948658a13872a0ef24a4c13d025205046e041a58652069448280d3035a03da0d2c0a51292034c0d280f69003068c0ec81d301f203dc05180d31e86241405289488fcb067419481b110021f944558a130de21c643cf863d1349284e46781ab142629747448e9b8a7220f2744c01b0016031c4928f4313f602948434a5d9426297440087e51156067419488cf036206ac38887070a6a135441e879f0c7a24fc38c89ff0de6197c50b832b05e617843b64add8c821c6252ec1b1033a1e7c4d24a13835616ac0d8819d14261e7c54d4a1389aa1e7c85a49e78f3e29fa4e5c05d00b2029c0b6891c919f06c40ce88cf0f72067248cc05d00b2006c005816b018d233e3cf8a609057006c00580c700ba016c0cc891d148a237c463894e836306ac0ce801b001606c439b882b0b42162c29c85352186413c06389bf0f72247452288df118f0694053896c905706740d581b100ba016441585950f72231c4678981072e24641de816b065624245098978918f06740d581b1105616542ad85470ab21ee446389bf11be2464473c05d00b2059c48e81a514f604ba463c63d0e6e231c55c89ca918f1cdc1cb805d00b224641de816b0ed60cac463870711ae04bc05588e69397272c4ecc7070ed5272e19383970e6e017402c8919077a05ac3b5832b0dd61c6445087e910ba24545098925200e24a248ac9fb212a2452415c737209e1e3c1be83a3074226fc4e5882b0f72237a4e5c7b9130120ae069832911de1ee431e89cb14a208bc377882a937f1ee44a7496d80ba016c7158e9b02f23a22415c3050e3220ac47ec8b9114106c60d589bf036216842ce90c3033a1eac4b688fd00b6016485949bf833a26763d587b914b9222e193899c902f209c12a42c59132205a0d8c19d03620b143d589be858b0e5c4ec81ab033a41fc4f389a12016068c2ca87910d321eac162863d11162b7411890c0a017430c3d5900b12d943163d58a96a0ff27640d8907f03554256053812ea0ff0a4c83f85ab05b641b283fc05d00b24254861816b20fd430e02e805b0ab6066284ac059211f06dc0308c94a0ff2414805c1ad19fd3ffe02e8ffe93b327640ce4a9f8f5624ea509c0a5025d06c60ce89d9036226863d589a093b31eac47e41b1833a0c9c1cb8a9f1d8206ac00d800b14260cac1de81d90b2a074c3c789d913ce1b74117838705ea031c2608ab9201606c255cc0d501a6256a509c9e7045e284c3d5888a953f016c16982a906120eea4f3c7ab13cd284e1938ec113b20e1c182882b0fd2228419387ab0c7a284c412c6f30e3106c619381a301ed06ae0ce81ab03622ae451c89b3158a1cdc0df89910eda1dac3758709153e2092445c0d501a62ab4445896ca0eb02ac28d810d1d2106c60ce81b120d32ae40df50399076229645388a495731edc0ce4a398f561edc56049d98f5628e20d8c19d035606c24aec7b7140506c63db81b09233006c00587370ed61c1c38480ca91df1c143b541b19d82016c4c888ef14560c9c48c81a30362072c4ae80d3071203dc3fc87e910560c141168231045e2ae44ec839305661a64562c79f158906c676081b1145524667608a2b00ba01640b581b186be24b20d5c19d084e016c00d800b035614fc48c815f01960b8c19583bd072e0e541c981b111de25744ec81ad1da701c465941b18f4224044b881b119fd207e038881e9233067438881ab09da109c29f805d00b20594213853d0a7e3b4c3b987a112322a1c47781cb12ba159c85580a914063d0e38487fa9da71edc4778ac5111625740698a870de2264419388ef034618f4572c71901ee27be84188aa88a70d6450b41ab833a125424981ab08a524663d087a3149906ae0d582e30ff63b0457287ad0f4224644f74ec180ba287a48cc05d0a76415c48c49ef80ba284c5768359072e0d1c51c491992320dc41af89ee923324641ac891495cb28ac1ac8a0283571edc4d98ae5035614ec0f24ae5932201643fd8a030de62a7c14688250f562b0254fc327056a0b4c4ec822f0c7a267612a88cb8e32209e40b88991151209602c801d00160a2433f82268ff70cac17a4453884e017402c81650a82415c22987b700ba01640b287e394061eee496835b1455114e02e905700b2059417a832b0f6e24b4515835514990b8e3db81bf8f7229320dcd0cd114506ae0d58ac10f5e29320d5c7ad0f7629720cec05d00b226741718825141e114c0ce81ab037206fc24a8164837f017402c801b0016032c0b241b9933a0b8c4128a0f08a606740d5842700ba016c02c801f002606e40df8165092a14f42ce84e3099a29dc1fa909d20be1ed604490b0837f109c00f800b0922))) (q (q (ReplayFast.packedGroup 6 0x7c00d8a9307a622043c787e3074611d44b484cd11f206bc3b585a11c7a3b440bc8f0e9103162c3b547e38e6e1e2c30286e88f771cdc2de86570dfa135c26584750dd117363d387b9034a0674214801f0026002c574833b0dfa1cb432a864b09ca135c26584530c3a0f7c53f83f70d362b844808a9b15622b542d986f908ce0f9c06a83d3095a3e5442e86a70fd222042e64485846e0b5415444538ca21cb2171c4850dd106fe11b82b283631b943b541a5833a0694196870905e6085410682f50852109c341876d0ed2125439b853f129202ec0af81b105c63d2c47c41b1869e195422d81b0834b06742148427003e007400d81a512ba0cec37e872d0caa19440df845b08a61f8c3dd41bf86761bf4396864b0e6e06fc23a84af12fb1e3c3c5897987421a723f1c05905ae06c4144445380ba415c21486830ed21f8c39b87a51386114c51e495d80ba415c0ce82e30666257455e8a35141e1e94574839707760b5c4bc495d833a0b8c1998949072e0eec16b895c85c70b8c848495d80ba415c4ae8a35141e25e61ac89ba92bb1edc3f1ca2b14060d644d941a58e0e069429d876b0eda1cdc3f1895b9292422a3f1c19d0852016419d84db0e5a194422d868303620a2416b87bba172431c52641b184c241b20d2c70700ba415c0ce8429003e00740d281b10e6e1dac24281bf146a283c1ad8936837f0cec396864b0ca216f437441b183621e943f141b1947a285c1ad893e834b017482b895d0f6e1eea0cec19d0f6e06920d3c6f1200e1c6447e885c834b06c40d381a5033a06fc5628957866a250e1cb83bc837f06740d381be8363069c0ce81b120d120f606b90068f5f285c0558a9a836306940ea81a7033a06c43db892c836306943d781a7033a06c4853894883633b040d281cf03aa1ebc0818f43034e109c26384d10a7e117441e81b120d920f602e8991131225e44a1907512f906c61d587af034a07540d38427098e14fc3b684d10362040c7a180ff020e0674388863d107a19fc32f89fe92931edc562483d8eda10a400e800b05b6088434187050ed61b8c2fa8313048619723d7c1a7147206720d8c01f0016131c26883dc825f20f409741a7834a06740d381d703623aa20e8c39d1ffd06c602e81d700b607440cc84cd09c6136405180bb03621bc437989fa836306c4005801f07ba01743d78989130a26344a1846701ae25243f0885f1146401c256871907fe33c40ba8d029293017402c8859090214440b547af83621ebc02e805902d6144429c894908ce120442c87e1114618f438c49498f562ab23d7c05d00b205ac29c90c483a3075c02e80590b1605aa0d8c327063a25e20d3c1a5099a138c26c819d034e2424492892112520c9c37886410e3222843f4885d0362151c2ca90071b7a035c48241b18f5e25240d284d9034e24942668929033a1bc4484832709c62484320871911421fa442e81b10206372c54f41b1899a24a426c892503a206c23d7c19d034e242419381a509b2249437884e31242190438c88a10fd221742668929020e0cd46e587ae83a3034407f80db200e2414576896c8363042485581d11209069e4a481a5034e040c0d841a79292069426684e309b2067400d800b133a256c4ab80cd1302268422f81a68f171cdc3c541a78016007c1ee801307ea016c02c85b10a22069c4d28a69213a42c46c949a58016007c1ee80d7134a1cdc3c7878b06fa0e8434589d3137e26145208ab9139d274e4c48a4513a62ae619382c9045e207a4dfc0d700ba016c37884670902215c3f4885d095a36546dd8ed107fa3b524d2c0d71ba61bc4233848110ae21643f487e110ba228c803854f134a29fc1938adc934305c438484270b16424c2b54981834a067426c84e3099a002c00f83dd134216444c089bf0ab6374c55c8a490f462ac26e9ca9b0f4629124c0c9431302156c3d189a49573151c009801f07ea26fc2ad8ab914fe1e8c5204ab9864e119c378805d00b2190438c88a111461fa43f0885d10b212a424183fd20be33cc0958d069343017402d8199137d255e02e805b12ad256e4a481a5099a138c26c819d00ba016c4d08957825e14442c5819915720c9c3f2895712a61bc43208719114622d44ad846710b21202576c05d00b605dc0ba8e289573017402d812f0b1606643f289429343267400d800b034a136406683350e120bcc1de8397077e3b0400f84e307ba133400983f5033a26842ce907913cd26863b682830f3e42624cec949034a13640ce84270a8643140ce899d033a069409789a1099a138c55c879f0de20c9c5768a7f1562147c32084670e3212044518dcd916a216255cc19d034a03f408289a1072e0c4c1e086f1056a08b431e888a929306944a48ab9121125260d284cd09c613640ce832712922ae4492892112521bc4320871911421fa442e8dcb0b2a16ac0ed810701fe24743d182c920da24fc44590a9045e24426e5cdbd120a035c80385470a9e24fc39b904f0f7224726dec05d00b6066406d855b032e24fc1ca87a3123936ee06b8179200d365671f83fd1c79364e6e68dcb07fa373a55cc4d90016007c27183dd099a004c1fa805d00b6016455c883d0b3a162c0cc8d93025204c46ca8dcd1b96374c6e781791d49364e02e8ab900b620f42c581990b3a1364005801f09c60f74266801307ea01647448db71b86) (ReplayFast.packedGroup 6 0x11842d587e090b316bc230482b920a01c448848018552090c34d47e18fc234023f4c8fd116d1f9602e805b072a039c0cb47e3884e40cc1cb85628fc3016402d8c9b00f632e23ddc8390f5f22e445b45cd86761cb2242c4fb02f2043a0d7c1d9077d06ae3f6883710910696106828882e70e7c154416782723a32097c23b0c2d04ae0d2819d0852006c0058167035604ac26b870709b214d426a90930ed61db43728173018a04ba0d4c393090905ce19981a905e60834341412f80ba415c0d585350e0e007c0058f43094a41bc1ef879f0cfe4262095c19d02ce0ccc0d2812b0e6e0e5c8278595077904ae0ce8167066606940d5842900ba007c00d8013001604ac48a812f0e123d0c0d4905705e6031c10684e3099a076c34183f5077e0ef43b48259072a1b8c30b90990f3e05ca097c1ab0ece017402d801b0016033409785a10b1606640d7879f0f5e1f944b841af80ba016c0cc8a93141e20044b4412f8036002c0d580cd0ece04bc83781db035606ba095c1a502ce06ac0ce801b001604ac32881a9019a173483781af8f3e06ba3b3c9370f3e24fa2e6c19d02ce06940ed833309070ef4187810883531c14199821505e504ae0ce8167066606940d5801f0036002c1f181a90f3e24fc54d8ad5035e138c0ed89e707a604ac066870905e609841df412b80ba01647a187af1d2a36a40958e8c835f24fc02e801b0016031c7a18a1706b6415c51e41a9835610a4213805b0036002c24181710b9a1a6c3b381af018e3d0c3dd8655099615ac3f187e115162a6c53281a915051f8e214869b035624c4490893f035224a23f0c05d0fc61f940d185ab0fd21f8474786b31d251f860bc87e08fd33b243598ebc8fc7029c05588d68fc3016c02c8e2b1b22168409c8e308f77006c00580c700ba016c5748a93126e23e446387bb014e3a4c71a81791d91173600f800b07c606ac02e805b0036192c3268a93159a24dc53b83d30b9a031c47c88c7014e3acc74681791c5917365748171084e017402c84cd03b62aa42b5854f1dca37f40958f0e8907017402d84830c9625a40e983950332065c06d88c68907007c00583e3035610a402d801b0d3606bc3b380c71e861f844f58901142e2a6c56a8ae10d2202a424185cc8fc306ac00d800b0ece031c7a180130f7617341fd83f70cae132c3f081a9140e2b2454588f3015242223f0c01b0016031c00f83e311d624a45418ddd014e3ada3ddc6930d1e27823b3c4e509c6195a2e6c1ab00ba016c00d800b018e3d0c2e684e112d2231c0e981988b9b006c00580c700ba01644fb8a651242254c47180a903a63a7c6d9812b1d2506a600f8013094e0fe400583e30356006c1fd865709ca031c7a185cd07ce1a3c0d445cd93c2282c54788f50d2602a4241c3d31d6d06be16a82ac8353017402c8e071f2a3bac75c83d3026224920b3c1a9034a0674214801f0026002c0d78167129e4014530879f14b2195432584d70996194452083f507ba295434d8a45149229441f3868f07a63e520b3c1af035206940ce8429084e007c00e801b0026002c0b8816714b2195432584d70996194452083f507ba29545228a490f7629441f38a610ad60f4c2a78f9082cf06bc0d481a5033a1e7c530873702ce119638388da82cf1cdc30e8a4508ca292406b81670a8e162c0d3831d20fa27ca23fc5d10dd1059e52284651492119c00f801b084e11d437887110c3a017402c897d0fc6191c326870914a2290427789f307a60c7438c88a30fc2216423f84830a22028c055891d03ae059a232c6f10e6e187426484cd0ab2290446f878f0f1625f4194830f0c12191c38c84bf14a2228c23283d30fc2216423f84830a22028c4e541af835206940ce801f0036002c48a8a590f3e298439b9005129e06bc36f86eb0e0e1c243828a4513e60f8c528831d0c5e1c6445087e910ba17343c7897d061a185c1f28767149213242668a4111be032c1e980a91d691d9e06b8467095917362a38559107a29220d7d005129e074450d8737122a296402e801f001606bc520863b11021e3c4be830d12da0f7c8498a510a7214d448e8a45021a0f4c77341af89aa138c46f81af0b16165448c88e6835f135427190930b4214e441541a9834a06743dc85cd0e6e07443b38915146a06a426a84e3118e1e3c1d18969214a06ba463c05d00b2162c2ca8919129106be48a88f91526006c00590930b4214e449b80c7118d06a63b389150e6e257411d81a90b4216543c783a312d206bc3b5496d803e004c2da90cf0dd212c41fa41af94ee017402d801f00161c1c3828a9307ba2b3431883d31dce39ac0bc8fa68353257453b81d1146a1cdc00f801b0026002c8618969035241041fa878b09821334258860f152623e437481af0e12283c06580a912d906a602e90cf159a18c474d89370352043476c495d92fa16542ac855b02e5245619d90b682e7004c1fb805d00b629dc56c8aa912d2189c1f38f151dd205cc73847678e6e109c02e8059003e006c48a87050ca2191c4be858b0b2a15643b385d10dd211d42448949825e257248ac73700ba01644a484e109aa138c3268a9311f225f42c58595110224640b38709154e24524bec737085225f24a4c429084e007c00e801b0f76192c53b81d1146a002c00f83df214a25224aec167126d252639b88db159a1cdc213805d00b6)) (q (ReplayFast.packedGroup 6 0x11d2250c7650942150a855c665201f01748075033a0661ba2853c5eb1f21429611b82aaa13b177c41750998c12196a84ac287212300e4033508b850a01b2844c4950191421e2d38540a0ff06ac1eb50798cd241d633386e8a0df1a14215874b09ea14a2834c221044a17a417a505f93961ba4334842a913f016c33285e1113d41761e4842a9d1b11247465059a19e1a72829c4b108e92576332895ca06b12c4819c09b08e940ae0108224956317ac52a40cf95620bd2064c0cf001a032244fc89f1f4d402e08381e49f2b17a42ec8f94a0131d743744fff82fa01e27f7c67d08553efe28586e89f6322641518aa7030e060c48e8ff107620b7a7d3c68114b31d943ae89cb14b21ba26dec17d1b793e564e585410a7e1d741714e2d87322682098c1311c593e4633290089de710d47794f4b8ebe1ba278ac7630d013c3e2e483d69de711ec1ea4eeb850a40ea774c7250b5a1f72772c0410bd60f8a76bc5ad1dab1f743ed8ed18e6e1e4a764c39d0e861e4a23fc5dd08fd3ae63df876a9d6f05f40b64eb3923a01cc03b8047053e0c4a754c073008e0c4a752c49907c53a7e3a585289017202c20f44978b7e1a0a243c487092e1ba274dc4f70a453a362e483ff1d193a5642588409d2712dc0744e8d87ae17f4420884b07d53a262f086829ce300e4140806688db11b40504e6f8efe158a71ec095026a043a71cc747145538d607080e5004d38b604a810e9c5305fc09188df9342237a70ac70b0949381e30483f29c071c2c2f84ddd806207fc05885bf08ee0f8a6e9c4c707e9372e25983f29b8700240394dc1807601a244fc1ed113d36f60a888b49b771d1c03b829f069136de0f580269b53123c3744d95876e0b7a6c9c14b0056018a43ec03f07c517b60a8887c8bb7176c2f686e895ef11ec1ec49c38dfe190c2da85f0800b201427c810f000a20b2088c4f9012a044245cc5fd07d522d604c811e91670a8c81848b18812127a457c0fb02020c4a44fc5d50c0a16f244cc2a300ed220e025807890fb026406348778c16091a439c60907ed20fe0258072906f16a4230448580ae1212223c05920690f561e283d487b30f141ec43d7878a0f5a088c05702210fae1e383ea821f015c08743e9878e0fa2031c05300c5110622384411385208e41f8822903720fc40d4803907e200a406c83710191fde41b87f6906322c4418486590fa2192427c87d109d1fc644c87f08db722d436d4855916a22ca429c8b51105207645c881c906b21dc41a4007913e001a416c8af105921464578872883f215420f483190a6107a416c851083d0c1641883048fbf20b418240078fbe001a576c15300d123ae1c688ea88a70cec22949018792240231cc6430c712ba602e905882430174090411d80ba0472091c05d0245049602e812487f30f2c1fc43f387960fca03cc05b00f12b861e58fee95bb0c8c57b411f80ba047a23ac3cd08e901b602c806c80cf016403343f587960fd22dec3cf0b790f6e1e483da87c70f241f143e187920f821efc3c907bd01ce02d807280d30164034449f8792127a095c795025506763ca819c905f0f244174ad98c22091a4bec5a112f9272e28089ca95930f2c203849e80eb016c2d0905d02060ec40ef891d00920a6c03a4ac585360c4a2f1c5d30bc61ba255ec3c909220f8a55cc2a30d392ac601e822492d301644b44aad80b2414a1eec3c9092201041ee45a38b461182554c7550a4d08ae1318312844708ac0078222954f016c02482a500e92a7e382876e95370cac19a80c49527063418949cb89fe1ba2223c9cb088e11247e8495392a619ea4fdca93028627ea549cdcf026e3b52419c305107e20ca4d2c7d9134a1f6a403c8b1100d2a3e01080ca95070ccc1dc4a7f89e6197c815865694d3197c32e85b50c3529961e483dc94c308441344a59879a10aa52ac3c900820f7a449c8930276053471448939c6204cc71c486d90da224c4224a4d949a385409d8dc2949b04dc0a78ef294931d043c74a458b4a1182520c0cb02d928f63c082a70d3d28e64d08540946b27cc0844a2b87360d2a50dca1b028604b40a38dc09437286c0a7813b1b6d286e6e881371dad285e371866d0c2e1a8a507c57f0a4d282e24a853c914f1d546be4889914e22224f0c1e103be0cd41dd489d8b26278236dc89d0db5280e01b8157013203324ffc0170449058e02c816293f704b46df49f7803210aa4f9c30f077127ae1e4853d093a122c4e947f3913e1fca430c8a710c1279e19e831293c31c943e948c789fa231a4e9c42b139f19b433586e880ef016c03b49cb93863edc2268fb0938711142218fbe8b33166423049bf9c0601f473749bb8f12159a4d9c77f0d3d269637e876e93431cf41a4499d879e1ba24c8c335077126362b8852693131d0c1a449818e8a0d222cbc59708c11fb641b87ec92fb124429f4869916221a24b8d0210a4d25b6383876892d30584034495d8c121a72405c8931015254e448886e929f0ebc1da83129293182420483f6927f1254276449f807e127c1ee491d8306061c189491984623fb2448c8771121240602083e091fb10942b248f9873a432247ac33b04d923ae39887990d261dda473c0bb11c70cbc17a48df8b42150246dc05d00b6235e18583070341231e2c78540916f0e6c1a34881872e0eea3f0c7e120d9217602d81a88fc3) (ReplayFast.packedGroup 6 0x1c3c06187fa950f2a5c560851f150d47f63d78810a3f70e641a351f980ba01640b281d702da02ec213832f05ea453c387853c952f47e428d851d152d47e64928519127547de19b87c7110128d619a81d5146947d63c1818b0acd47ce25b8611062528e651c81228aa7012c41f83f502e2129c2a951f1865e0bc245cc043117147be1519154a3db09e403149ff801227fa8f5c5b50c2547a604e817b023d479e19682f0a3cb17a42ec86e8a3c7073441f51e1863a0ba28efcd711067020c663424d864a09321c4c3891065180611885b30c0147763329145149210aa8edc5e1050e40428ecc59108b9475e0a38573155313dc21d8aa8a3ab10e401783d4a3a7105424883daa3a30a7c14d912d239f24740f151cd8b3a46fa8e5c3d50a4321b429051c980e6078c0238049129d471e89681e2a38b16a423151c38bc21a228e0c17d107d46268c48062a37f102c22e51bd831220fa8a6c3cb080e410207cc31b229903c607c82fd01e146ee18e8716a167013485951b9874604928dbc03b07c52a3e01e8a8f045146d6465824ea367119c24051b1872a066c18583bca35f18dc44551ad879610aa8d5c04b07e946a62a780d70955466e19a83bca18b00248624483866a120a0dcc1b905d13dd6091811f07360d22741c03d019639b6010822687d3112c1f44e6b812a1212725c6f10e2d39262ad83a30f2139167358e451c9217147254e6b9cd617242e58e829cd739b42e38e6a8bb7176c5f4c04107c50dae1b5837106be3062596cbe917d62ca41a88b2c97d72fa41aa835b17d52f5e8cd8bd70c4a2f5279ac2832291300e601862f180d2fce13f8f7497d32cac5f4836717e5300613a827f1eb12fee22c845718012fde6f382791e692fc68d48bfb17e20d445fb51a9a3522fcc1ae8beaa3530d5c1b48be8a34f318433b8bfca2c3035c0d35071801e01a206cc0dd01b2009a80bc1ab00c536666fc80851b3107fe80b81fea0d74584838906aa34b183c1fc4e639cc637d46d080851c21398e8d28f8500fe398a8d2c08b00fa39ea8d1ccbb010a34f2219c4331c1e10b46ff4433887210cc7cd51a1871a42f28c9c4931395353e2a490068803100c2008d4ea0e302148384e6780fa399a8c8d1932321467e3398b38a1f31bcc87c519d914a22528cdc63d0c5231d25f3c6270c7618fc5f35199809a0fda8cbc03d0189465632290cea22300f488880c6a32718ec31f863117c546468c886330c7a31ba8c8cbd70c5e2f4a8c7c00d001203a28c6c4bf07da13ca8c5c663088a20b28c4d0230a45461e02183eaa30b1cf45155183a04214aa4c0c19113020064039513b824644ec08f51818eea15528bfc00d00d145f619c826a87d3010c1f4517b8b56118a8bcc50903021592088c11101620d7429451778eaa14a271ec4f91c7921c64368528901b2034438517587aa21b4291517382fa01ca714ce29023d45c62ce845ca2df1bbc389516d84861852320c641111545ae39b8559209d45a607b8587100621fa8b3c50902414596013823d0625289e51383a8a027090c80947398e721cec21550e9807e43a28b1c38d0eed45866478cb9011632fa8afc009002e08a28aec2a7030e01da8adc1610a7d0d2e1c8834aa2b307641de5157834245560259030a2a71cc43bb51518de203cc4f78716a29f1c24473514d815203ca515c1151455452e39285ad09d945263328684a28f1cdc3c7498d89ee26328a2c4fd0855450e4e5875d0a792af60208abca2830e8c3c9513f88ea41d288fc59f223d111e01c8446a27b23f42b183a30f1943ce87988b4a2770e6c4d0407582be01d289bc5a1226d44e62128682a26f0edc39287630fb944d6212853e9b53011c82144a3894636a2898c03b050a177c898513382c2422a898c06707c614ec344512f8a06048a896c10701fe0c4a895c151030222d283ac6890d061ce483a512985060b82893c5df202144960c48072a24710943404669876e0792245c6690cce127424586e8a2430edc170511f8ec614f242fc5eb10bd2af62f58abca23b268409250598cca0a8c55390590d05446e2ca8564a233062444c51178312159a4e9c3cb13a54456284819ea1b7436c21551138cca1a7a882c70d2209444604b8312a21f2b140c98072a21b16d4374510b8a0e10aa1ecc0350b960f62884c4b707e9441e01b815700d1441610d82f2a2071dfc34d50e9893243a287ec43521fa0f52880c15b00d143fe21a847b1de643f64368e9aa1f71d3c2bf852aa1f30c7438a50f790a2219a87ac40f10e5435604a90d48e871d0c1ce878ca1e70e6c0914ef380663bca878c285205143be286850b21d926060c8850900e601dc2158015053e260409250ed8bae179c374441fa042107a875c49121d3101c53250e78076111a872c58b0a79438e38285f0a1c311344164ac580e62b14818507fa0fe018a3fbc7f710e1437e15282a7062543760c9819506252b161cf8ac49d3715cc74d415982b2026409150db9302048a86cc4b908e9174e53283df0ba6121a86bc20b004d43560ba810f89f6043a869c59f0a79434602380490625432e020850d0a16176c1f148b9889222e2549c18f1525217e14182228957119c25584811b9a217a864c12513130e744c450c789322992862c017044d430e85e881104a942e608280fd062542d61e5901aa167013c18950b1895e)))) (q (q (q (ReplayFast.packedGroup 6 0x495692a8d0ca3af219c8eb52678efe2272115c25b0455499604e8124a4c7140c2a152618c16416a92fc8910cf5202e02b84fb10162a2a74dc14108f63a6a92ec503024148c602b9230a4171424905525b873604640cd525990f2495e20183fd1ac949560468d46a32715048c98544a4a734bc2018d3482b3140c0ac5251853e01dc1ca82dca1af087c86b524f84463d0c170502b801a40aa926c143029e3c5a799c2791e65492e0b7920b02d5492621c802f0272491c811d02300c5491e27c81390a4d491621286849d673acc188924380922b12920c04b107e060c562523f82fa048291bc283246d3a660a781491d312ba609b81491999237e0be850302aa2ba40908015247a237a79bc2791e6d48f614f818700f148ee27c84f719ed48e62b7857b1b0d48de91b829b053e3aa41d8826505c148de818807705b6011c0c38ff083573bcc0d58d92a46b156c2b084ec8327011c0c984b5012e03f40744f2b8ade15ec7954e9d9e4a052c74e52338d02109429e523189f620b2917c5770b023f720c6c073031a2b12916c9a102452076408881d053148960c88072a44700540394fbf8a1a3efa90ec18900ed48460249030a41b00440128220a417026409252098e1a0bca8fdc6dd0dc617d2754c91d1d5103961518665157222cc34f82db05ba01dc07283a30666400a8fcc0e7062547d61ff83d6a3c30ec4170518b8e0a17d25f5c0db1589174e20a85d2800b015c002436b86d62faa8c3c4312315454619491509d1b00d47464a87824e2a1a8c0c59b23e92f9e3d5922497af2f9c5eb515986564562744c2831d112bde0198af6936f0e544db479d8c3e1e72895c44b230d43fe1c5920a8c03188c30050e58de647821ecc43707b1209618e8824a16314148584d93887a364a48cc6231231438601d8a6488a71bfc22940cf819e088a86ac571230141062d591be9ef31c342f74ea5879641024bcc9790d3538e60bf83ab03c136de2ee86e895ab14048764ad189fa4392566c14121fd2b0605a80268a5b14b42154ab58966103c7034aa9809643d24cec3cd13392a8e205845e831f056c281805900d200340088ae9031e436a545c12921a929be143868694ab012c8a645e58bca2952528c03f1d4928be284912a9417140c0aa897c8a5313dc294411b823638e2503c41108bd277627b90e0936f073c8cd49958ade462c4338aa892c3026408e49318796013c6db48f3896a159242ec05d00b2286a400c54b1079030638780c111c51f9605d91f88f3b08cc3488fec85771bbc31b81d1864e1c520e2c05d243a1e540e88ad120ae28bc0e289b706a60d641af8a51140e24c43e682bb152e453c56688bb151623cc45283291c9507160e88ad1243a1e540e28a510f9a2b3415d88bb114a0dbc4ca8ac12376281a1b7c3270c7a1c6a15dc05d03a22b4482b8a2f243a0aec1db836e838b0744568805d20ae28bc1a88a0706aa24c48a788f30fca2ad40e283211582265438483a50f3a2b541c5921d0f2a0b2c3ed872907520bd441d80a30ffa03c23f2c05d03a22b4482b8a2f06aa24c490e85ad24451e7602e81d115a2415c517921d0f2a1f0c3e087bf14a22ad4566835506a60dfc1a8879d064624c44db8a07115a453c56087e711e626540e282cb07511f5e34587768f3b0744568921d0f2a10a43df8737159a0c8c38b871b0dd61bcc378863d140e2a2c4ca832d05ea2b0424a86830be50dbe90e81d115a21f0c56a879505760e2c39a83af0eee1f8434989dc85770744568921d0f2a1f3c3e187e5156a2b544b08297871648220e8c4290e960a5c90e82bb14a21a043e481d1145e01641b0835d06c626dc5038931051a0edc90642bb852e07441ab8a2e855f035407b4297852e294415789dd06ae47ea157c29714a20abc1b689b706d22b0450342af852e29444ca831f05762b541c2874b243a1e5421382af159a0dbc0d185ad07522ad441c87af0f3a152455184cf098a29bc22e8a8b0a7a115428c8d6a86df0dbc498874b0fae48721b7c29706de29423ebc42700ba01640b581650b3e282a157c29714a21d2c90e805d00b21c443eb85ad0b3e0dbc0b58930852f0abc14b89dc855f1d2c1c9885d08521a043f082d3055d1f86214805b10020ab214bcad50e9610a4149838d0d3e1a0434988eb117a208414b8f7924221f827bcc2d7136e19dc7bc4297932a0afc1178296a457039c0d0521d9a7604ac568921d0f66294290ed22b15aa34ec0958ad1033a10a4199839707761a043d5921d159a480c130834ea45734ec095879915a147ee8fd8a2ea45316ac230522781aa03ca912c6ed0c7a1c52911c53900ba01640b5835512614886195921f8e120bca90ec0591d8228bc90e82d7051948765038359136d486e05d8164a3771bcc8dd52198d261e9c39a9162a42f32dc03f8d2ea3f701748fd479d8f3a48563988778855f26dc02c801d0016089415751a184664682908c2c3059e0b34908521387321a7a908c9dd14a221744ca520f864223043f383a8a17742ec078485590aa228a3f2c05d00b6066421387e50f9e1f0c2b1520d884e017402c816502d6030c29e520b8e6a1de217bc32d0e1a085417b52098e6a15343bc5207881a21ca513c31f144e093a902c33105e9480e198870305e5480621491ff85061a12560c42900b20cb4106828f05e61c343848680952f) (ReplayFast.packedGroup 6 0x2cc1ea511f865e4a52257c58b095e44f280bcd2f15ab405c64c4a8b8922167c3b1911f246613fc56a45558ec61a2227dc8a522dd05d60ba8a8b09f6155298bc2f90e1a4c5a98cc33b04d54c5e90182f905e20cb432c86df0612186a98ac0891a1d4c4e20a93118bbe0f6a905c19124154c3e3538d3aa61b0c9c127530b8eaa14aa8f6c02d23d930a61738c28935b26b40fc89b89f8700c409f82e7015907f617381fc9f831bb4445429f80b60a7c8b24fb587fa100c7e14807900e3f541ff8fb4900f0ff42018fc08aab201c43a85549e1f10b421a8e0a83ff3c3c2e481fe9d8b052476241b18dc206c2748c137029e3a42984d209243e1a22917c57d245d4c1e2bf8fc6a60b1c948cd5303824a05b2246c48d0136031a980c13702863b6a88ad11502454bfe76b8d369d1b010c74652fd84be096418952fb8b22118297cc07f00f63a5a927c283249d169e3b185a724654bde13c8d14a49f09842f0924f23854bc618492f0a5eb01fc03d8f1c9d8b053c7624f1b80fe01ec78d5217a42e34d2979c07b1a19485e65b921725a64baa978c30705654bbe3328680a4731bf43b55033a47235dc2ba8d7e8ee31dc408f487980fe21e2250c4a10a861d748195023887200bc4c6c14f20461d4c4c6458d8b1a1182976c4250a854bae03d8cfea5c744e489f52c985b60b841c99043233549861898edf05be3d961cb869e9dbf0a7415083129daf10e40178ed71eca3b7c69a5257808e0e548bd4beb97d601ca76fd0851dbd494e2ce8460a4632dd43398b6ea43b105c8e251d5882e47628bdd2a9044d3d962e283d710921fb413f8f64a02f022467f4f658286018a76fcedf1a5d3bc627185449dbf022476bc10119fd395602492609ad301fc6654a0f997e21e603d8d0682033954507915502020fec9718d6924ae21e49648ed69ad34b4c72a8a0f22aa0404971867100be35a41db82df04c20edc14782dc9ad335d41fe8d68941f283c08083fb22f6494a76bcd8b07fe35a2507ce55053e0a8c76b83b70b5a1c948e38ed4820348a408092ea8e4f457428acaa71d51040672a8fb1020234e2220c25f1239040608086a51a6904069698101088209846ca8ed6888339540809155243a110413f8515076e0b7402f8671051d145633192e31caa00bc21c83c51a4e172c80f86a9108214547e992311f96237c778410184fe1a949718e5505360a7c39392ed141e291442c802f08723f7c75481ab04be3b3408082eb202e4752507ce550d4a198c21c83c5148a348496c901f10823dac76f8a0f1ec93b7e8de883f02fa3b7c9188f6ea5db1c9c975cd2f25d31aec69a52d58a1e10aa8e8c6a925a91c9e72a829f1dae0edc8e3872723a13b5e9718d3a9303016c4c047278e4e3b5a8e8c3b70b5a4742973c3b705b94b9669a83ff1a594b8e91486bf1a5d4b8611891b5864e46d28e3d1250312165490e8049053e471c1d88ea8a5bf172c44740b3908a1fd405952dd80fe332296dc07f19694b5635286a71fb1395672a83fb22f6485a95fc70d11c53db69698d349cab4b5495f802f087209fc72a8d350b8a0f5c03f88490fda018c96d814f1ed229147b652db8d7234d272ad2bf25b61ae472a52dba5aa331296cc5cb0b8a348296bc021001e0332763c149029e3b1a96ad2d3242d48b6006922ca5a7105c8bd52d1a28e1a7a84cc40f21314b3e14782daa583052403151f3a1660fd48f983f6a57f216490b48919122079233dc27f0b8a00bc21c867a9123036c0f0467ba02e0f5a28ac053108e21044248891105a1fb433d851500c5466630492c123324afc7f852cd80fe32da965cfbf02494b262d78462a58f1c9476a52c5934226243ec5017829e405a961d2bd0e0a197a960c60910e619748cc804f0e4e0c4c95fc2a10f021a8295ec65f0cba16d42fb5111915e444295dc7250cb9283e017843910921fb4031884100a60f14331928d0a2a223a171c49305c51d3e3a78a0ea5731c9432f527f99ca11ec6be47838f061f6a8eac439005e0f5c8ea85bf24fd47d621c802f0b8a47d295bc5ad0fb14ad639285ad0fb549760aa925ca2ef11ec27b9176a5671cac19f52b1810e341a7dbcfb71fad4abe35586bd1fad463e1e781ed004d3ede1ff8fb6896b12d48c752ad8e0a17da955c0891a014aa61958312a54f1cac27852a1a54234ba8b9d17315d948c622692309377163c27e89baa54b1a6432c52a39de621b49515173801245ca951c4f908f604d429152a19a521b0c69b529f849634d294cc04b25314a767a18226a5371d5409d8526a53312cc0c485950ad20fe434c8078a0cb1f0c8325297851a27fa94ac0c105ea1c242a2529387260eea948c3930555461e8c38d2e911f10dc1eb888f0cf54a3e32283f8a51b198c224882ca517198c2248830a513461c6505287872e1e428c3d1871a51460e779847b0282460c42252858e8a0d32941c61107f14a063928658a4ff11dc7414e6f895e39ba8c3c08d19fd015e02b9186a4fb15bc685527b809612cc1fc49198c120fe2443c6db110e246244dc89b1141461e27c9186a4f30e541dc4efd8b96171477e5277904e1c52129c82704a549d627184dd0a7949ce10691e6901320243f980ac9e1f00d4787527181b60c4a92dc0e124b549be35d86a91f1949b635b86c91fcd49ae0108220832b0654934c2a71105488e0c892230249)) (q (ReplayFast.packedGroup 6 0x2dfa87dcb331672146459850c789a20fdc25f501b865e04227b1c3911ec2073c0cf925b0092009c01e81089ec307ac1894f2da1ae4822560c0bf158108d611c82349dfb00e40344ef9887643ea71dc66d0855154e27b855298ff11ec8ba4c7188164762627c979228d310621c83d69857199455382a32646465403b869f200a1a02613d12d254d305e1068c18846b08d40134bb18dde18bc38a42b1846e0ac257cc05b203527de29c876c8fe334746bc824b1a85023e0b1808f22621d5469844138826117a3f7c6931da1023e0479085006e43c48638f611ebe1ae441b8f628b8f309c1a88c4e81231b9c371850e811f4124223803721e2421404785c707a20f0c77c8069220e40a402c809117621fbc62087f1182e01c403b8e3a8fe30b4c62987f106a230aa3f8c0a3018602ec9018c7b15f2322c06987b922a11fbe9428347069a0e643a38c1713ee3b4a2e3c3d11dfa171c796409188c2421401b90f1088e0f441e18ef9220e023c15a904908a2028c02f8591033201bc04887ef0ffa117c27084c909c6322c63f8af90652489a047d085006e43c422383d107863be4883904901464b5496f8c710fe2023c5d847f1836a06b464184e315f1023e15a805f08c211442c884e10992138c0cc8c8b18fe2be4037832901aa03d43f8808ea5bf421401b90f1088e4b6469185c91b114b561fd845e92e310dc80f92d5108a10744b852d5806a4b7a827d04f08c116ee36e86e30bed07be01281ef0dce1b8c2dd92d4a6a71bc44454be38c522f8a4fbc9f720613c463178ed19da21c5277fc63d0c4a18bc5f045c78b8e3bfc2e48f109df3058c01b90f126a51ffe30f934e8fe31fc43ff45c78b8a171c77c5353906e1db29a8c54d1e09192e325812ea69f1a3c9a2534da68a4d2e3458ff8a6931cd49a3c693268b1ddc3699343912e22f22dcc23f0b7207ba39fc34706920264286873ea5630c341838266a55f1a7c34d928d8486185a6dbcdb70d0145be27b928d23ad442e20891d895a3124c568502d8792442c2e942a7854e01e2798c88911293b468ce86d2983b08bc15e825498330cb490f4c118c5e45ba607c32d062530361d08ed0975319148164ba7841a480a496c92d06b20dcc1b88b62925b24b45a78377183924b61b0835f16a924a61b983611831241649489050a9624b213ec27d1e612e965d28c0d174e153c6084ba5981e2e942a48ba8981f152c2a68c0ea5570d4c1b683651839417e1e485d720bd402e2d6900a9cab096c72a46c38d864aba93cc08b256149be04592aaa4db1b0c93651c38d8649ba8adc1cb24f13cae2be8f2a8b1f163c8ad46678bb2199a879c09921e5221e37d88869377062c4dd50db8506470a5f3c32717cd2bde21a8af6932b10bc4ca473f80ba436a2f6c73f085515ae1ff92fe893313342b5403f807e040c24c85eca2b713f48ad500b876a402a946c3c725194ade1db92b6a63b0a2c81d45d18ba24c729a0c3d710da149a333c1ed0c1e199a99fc66d0ba54cf60ae8e70a333103c8cc50599166012c82c4da991662a9c6d4533b82a637022f8c6e70be14ce61438682a66f11ec29553358d3625e4524533387f64712863c03f218d4c6e206845aa04b13041f94d93829640946c945518ee61542646c7b9191931563cf87a70f323152646c7b3191940de16a83332525213e42788aa91af235c81b50c78822431a74dc4351d351a5e34b82432635421e3b19086a6630a8c6ca44878b6a121a923c009009e40b41ef510da29a00248754ec38a0a141c212877f22921a0c34d875f22193a762c981ae990f10f49234c51847e16e430b4b578c7a43e2596c1db23360efc1c982da910f0c6c05482e88b6716cc443436b965a0dac5ab8b4f06a62d425abc36506b22d5a5a9ce9d16a531366288ec3189a1e9c6434ec38f4a1ef462b4c518f721edc3cf8c5081bb036c06e80729d3b0d641b88b5c8ccf199c2de446d898a136c1fa40e181c2044c05c846c828b40c41cf8072827b04f474e8dd4827b051470b813d1d8505160a081451b61155e2ab842aa45b1d8c8a440e388e2038c0504e3982b6140c2d089690a8238e4916532f872e0e443a4532d80960fda844c15f02064222995c28304c217841115329881e182432e53278cca4512992c67f0bed42761fe92fe83fb00c40fe4415882a4272988c40926214c8e15186650d39488e284922296cf2d9c1ae8b56a643031c19780cca63f41d43b28688a63b177482f529588624a52985c1472615179620485e4a62f4c5c2a0531b8b6e185298bc4c10a854a8e38686e89f973f2c2b98fd2a52b022464f4ed5a0863b52218ccff1e1e10c4697803721e244f63548d36a26300dc8788d36a21f055c7384f0f9a5e022464c4a518bd629425f7c4391e1d10c667f8d2f0862202e3578d348863405c94a8431101640ec695443199a634bc1fe842d252a405c218857d159a4a8c69b8d3319da0a149128577801240a2218cd31202e34bc2bb842d08622fba2bbc57719a52fbe69b91311a5515de94a90170aee01b4405c2851a6d15de80b9295227a34bc1f2868b262e34540ad85770d6611645f78271205234dc69d8d3300121d8c2cf880a97df0b9c69b8bef1a75202e392910f07661f722bbc57719da11241e3880b0d1a05d25f7c2850b3e2fba94ac6a91a5d48ce248841521c144f622390168167) (ReplayFast.packedGroup 6 0x80c137882b065e0b6c103821b043207148c88be3090609146218ac11786303e0ea810897cb01c422c81b51c7d2f0e1378203177220ac5db82db0436303c5f18207043207148c88483048a310c5608f430e7e18f45e1836317c9310e31e8996981f18f458e4483905618749549043072a0eac1f78483178b02d48c78ac10796185a1f7c3ef00a301dc0284bb79772080c39f82d3182a2f8c38688e70c7a189458f8bb706be2f125dcc203181e30545f1870d11ce2ee260ac39304864aa25dccc0f05a6080c30e873f065e316c6218c150c522ee2621cc630c52310c5cc4c6396420d7c5e34c5b9dbe40ba607c2031756303c16d4c3fa13a065a609c3950756258450d43ed987e0fb46094c0f840609bc415861d065e081c10d81c5159e2e4c8c88be3181e3b0456083ef0c2e18643359260981f09bc39f8c3f1e860d8c6454bab865e2eaa101c26f10561cfc19782d7042a080c61f8c1307da2eae0ea80bb02110fb61af8b92840720ac12c8203208626da101c82b065e0fb408480bb1ce2030439f821517d2080c12c826f181e400c8218397065e042405d896101461874060863b18ce138c2668b6f18b6318c5d58c7314361bc406b854f0a2212aa633c32f021207146378ab718ce2b041f78da298df0cbc08480bb0f6e11646188da308c627ec5b74c31a37e35d2607c82b065e0fb408480bb1ce20bbc05a80c1042a0b545f4825904de187463684e31b4632048aa91bf25fa410c1cb8db318621edc7b443ed90560964607426f90560fb412c826f181f0eac607463182060bd2137c3ed05ae1cfc16a882b04b216fc060832f021202d405d82ef1ce22fa4137863109c613446378c0e98870d7c6214c6f881645541ca8397075a25846d98569186227ec57f8c6f1fa530c635786c50f6a389a601c1b51e0918c631785bf0c62300c5b9835f186136ce34f842520a6273a137c32f05aa18746d18c75200609bc09783970cd61a7a63ac61f0c6218bc63a4da389c62a1e230841887db368c54385bf105636cc10382d317c639141f68ac11d820fbc9548051072a01da722c5bf0c5e3fd21f6c3ed2035384670880831b4136ce1f6882b1b6600f480d4db3905616fc11281eb07da4b226cbcdc70106365a6d1c5bf232129ee6d98a7b1b4604ec6d64db382923a42526ca4d174b2c445918361161529362b48a4d174a0ddc1af8bc88b8b0bd437080a087db20ac2df8be307564aa412182db050608640e7919107f603045f481d51ce20edc0ed8a870c3a0cbc23081031c8a0bd47a1911f0dc21b7436f878d0c2624c41f680a122f2171457f8c6f1f523f947ee91311d9531be35686c51fa1171663785c525fe053c0a48eb08b8b322470c85c51bf532260a68db30d6636aa637cec71b6a386c71291311c012a1e2df882b0c3a0304197800b003a016421387e5191208945f4828323222f8c63782f51e861b742a1885d03b60eac1db8461150e4aa4722878d12b63b1c70d4e458c221062637c7e50852109c415861d01820cbc177810310ba14fc2a187cf23361da418686e324c21852415c32f2412480c7f98be30182488463791f10176109c2a1832f241221f40e2805b0c3a0b5416b93091c8a4454081805d00b621740cb882aa22b187482a4ff38182488463791f10176109c2a1832f2412071421482f30dbe480c30e8e5705aa400c7b28ff29caf02ec644810310b9322649b8637121131be72b911498db31b4313863b191131b6637862518d94456197861d04d647c419782f30dbe480c904861d17c6185c1e5919107de16e45604e57865e47c405d80b5017e488490192090e7e030472b82351d822f8a311cb990c462c825b2cb5d16c21e845b2509da22a047259acb9516be0d8459a4ec1847e3b0272bc30d0032108421185430246395c16a82d70d0241145628103032e427451889b906be24ca84ec3c90c3a391450d890700e2244a72bcbe30486108c3408e569feb267c3198ace9caf4114967473f865e0e4439f8e5705e52f8e77f8ff517c632227b1c32f079642cc5604f618a3e14745444ec1848a2b025c1d2591aad22d697f8d56913b020c707473f87223b0419788b523362e0c39f811b13422624189889d00323d8c2c987d309a6158a733cca717c33c6c6624827a61a1bb44134bd59f92385c7dd909d1f412f4e5ea8bd30c5218fc6364bd397aa2f4c3138be097ab187c319863117a9227644e8ec1065e0e441a48313116a0ee45c1873f068e046436e82f5017e24c411692fd0e8a1b8c4c489a11ec22b04123869f22a20cbc1dc92fd056a466c3ca81f101821a7c30993051cce4a9c54c89a315ce1bc49868827904e1c4a953d2df254e24e296fc6ed0e26228445487af058a4c344bb88eb134d4a9e1bb89bc9ccf1f4c97e821b09c6197a44ec32f07220d2418986dd05ea22d41dc92fd0e8a1b8c4c489a117061cfc8cd8f611d820b4c120829b019e2b040cf83c90d0a22742f74b839cae239a39fc32f07220d241a386dd0e7e0bd2580c27f0eaa2ce245ac1031ccd1cfe45a84210e7d2bfe57f8b011706153c5c74b018a9a152c5c34aff96022bfc2a48b08a4b7012414d80789ef71cf41a54e67865e0e4417a8e578dba0d226cecdf1010a36726ccce571b32022c7334e579bd63dec03f8e56a44f012403c51518c3a184a22ec45d20d544c63aa814d08f6))) (q (q (ReplayFast.packedGroup 6 0x20c64a43ed84fe4bd472943e192c2073c9218bb6853f080c39f80c1053e1bac38487030e1a0fb48f880a3017e02ec1f083f102b2058c24f816309420b5c22f8689165e2cd439983d308ae3d046fc8f9d04f2467a399cb3116b60d845bf44a18a22197c22f84a108ae35ba250cb1516e62d645ba923117ce1eac39988550ead127e2a281db0a2229ac32f849f05ae0e541cb83ad0d1245c426684a10b87115c4fd44a1894220f42e18c5f234e31843cb93011c4920f61bb8c768b87170c1bb8c648b8746cc42b8dcd20ce228c2bf8bad175e1e5c389457f8a9e20f2250cba317fa30248d48bfe87e30fb48f8810307e1127e7f8865e87e30fc41f691f1017602d405f829f0e1a1c0c38486dd04061cfc060849f075a1f4c53f84a11056258484e920b1b524502250c29f0e1a1c0c060873f04061c241f691f1017e02ec1f8849f075a29fc821846307c215fc5c18f63047e118c250857f88c62db462184591f9112865c1932d17c24114653449fa336127c16b865f208a466c1cb8c1317d2362a24fc393072e0df41f082b50d12019c24f43f1853e1c3406083ed23e202fc1f080bb0e061c2410182b50e7e0fc432f82d505ae3fc4344806706fa0e5c1d6849f98262c0459a8c3f165d0fc61f691f1017641141f68203053e1c3406091f1017e0f846ab83ed040634840ed829f0e1a03048f880bf07c202ec05a87030e121bac39f83f10726466c95491c5047a0a6c1208f63213a2b045c18a6b12450fc60ed80c10e7e080c05a80bb07e2304c50d92a9242242721f8c4cd03b60fc48cd87950f92471424f8b6b16ee2dcc5b78b6916ea119c39887130b86226a24fcc6724b10fc615a837d072e0eb46c58c5b07e230fc5c9879f172d0fc65bb879716e50fb614f832f05de22d414f87090e061c34177832f0e7e303c7388afd1862030448086dd0dc2080c08483ab039e0edc97e83ed2056028414191670f1e0fc4250849f1f4237fc0a58eb489433b14710449f8202385c8988db087e32fa46708c6f0afd0fb619780c10e7e080c14f87090e061c341778c3115fa04240e783ab25524bf41db8c0f1ce2240436e811d07da0fc424f82d30d1212845f48c731ebd12865b88ca702023b1224fc1eb08c639c416d8219050624c4013849f17aa248c7b08a7c87e3118c3c6829d05b6086414184a087db0cbc39f829f0e1a0bbc3848703181e03041018c3115fa04240e7811d07564aa497e83b708c61b7c004824107e227fc14184a107d931ce7668c6f9fd244c47ef4c31865e303c88f88b583b6042214fc32f05ea040c14f44a19ce2120c97e8931093e0b6c10d8901116a2f546e2813b18850fb657e86a107da4aa424fc25912620b6c5c1821b07c10fb673883ed25fa0b6c10d890111690fb671091d11c450a7e19782f307da128414f8afd09a6139424f4afd84c2197c32e821b1785127e39f832f05e6030447391350a8a39c4130917105ea127c0ac84e90e4a26dc8cd8769061a0e5c1c986e30a024b24930856300ee086c32d861b15fa27ec3da8d9695fb2bfc57e8c6f08aa30c47e786a71fa131be5bc8b8908ae0f4c7cc4afd95fa300c5b6429f8182239c1f6832f22e20bd424f873f02b2144405182f304060a7c27284cd0b3e26dc8cd83971ce229ac6378b7316d62bf45bb8b690de246a2637cb8318cf46ac733429f91ce0fb4197917105ea127c39f80b5017e0bcc1018c6717060f2c7388e6722aa012c14f4c6782b239c45358b6d08b235ba5e1cc1505b5128619782f507da02d447382f301820a0c25091390a7e133489f44a18bb2272c7ca84cd09412cfe2f0865e8aff2c047d6821b0cbd0fb659f83ed23360e4c19782f3178615fc32f821b05b5318e633836116c22cf46318b1098cf2c2c5938b3718c708bc4134b018eda2c0462d87530ea23e8a62dcb9d0f3e2e82580c76d1f4a3ebc5808e0097d32fa43d88799171d2fa65ce87b7171915fe39f88e7167e466c19782f5072e0e4c1f68be9182626dc17984d309ca2bfc2b4857f05060b6a2bfc76d0afd310e5b48b750a322db22bfcd771e0a361c3a9857f17192fa619788e71ce20bca5e1c32f11ce0bcc7388bc2905720ac76c813b1e492f0e19783ed23360c3439f82f511ce26dc4b082f3040603046c592c904e2086c4808cf91ed62f0c3a98f5f249237925e1c57f1e0d0fb68cd8393072e0df439f832f05ea239c1798203056a030416b821504c22fa42e68e7118263d7c1f68c3f16e62f0c5bb4c3f87a62df45a08b8116b6115c3cf934887db0fb45cb8bc38f3e3dda59fc32f05e60eb497e9043167e0a6c9084b3f8e7e0cbc17a80b511ce2edc5e182f3017e410c4988203018239c461f821b05a6240495c91c517062cfc57e8be100e2367a61fc93103d60b6c1128c1504823cb41e4892308be4aec5c14bc3865e0bcc82183ad05ea02d4473873f0c4d2dc6773813b1f4120ae0a3812d1de9189e7388b7084071cfc060832f0c3a20ac1018703069e139c27282f511ce0eb41db90430f9a151405a92fd1ce22f0c3138b719436490c84e46278c4e2c5449186291d822dc2313c63f0c4e242c7608b1e97872174490863f12112cbe5ba8b5906c22cba5dcc2f51e861c343444b99973218f43128b1e97332c843148b98976f0e5461f43f1848a185c1f884e889070e5c954426f839e406a101cbb71772) (ReplayFast.packedGroup 6 0x242449bc937025a04dc6e349379b7224960a18ece922324440a3813b1db52446793812d1ded24260939045120120ae8c8865f1055240645a901a90bb21746ce8e0a916b4aa41ca860b00a21cfc081812723e23bf445a4893920224144498909010a3aea484c8930266021477649059d5e04cc77149019202224c042814d02763a2a480c14d02763a3a45ac127223e232c08e80151ffe215242ec85d00fa0524757485d829238c242ac8551a86328c03e8cc090ab053c0a68c90904f3abc0a48df08fcb33d409b8ca28fc733040428d6a8f6b2f6c28f8bde8c170e4c95445c580e60aa2207c32f158204221f6c3f90cb2106214fc1cf072a066a05ac32f016a1712101c361166505663cb8b8e80a30cbc02882f307da410c1d686dd0fca0304904887d2442480c14f84e309a21f4c0ac82030f2609bc827841884df013c94142038fca0cbc02882f30dbe0fb41d6904302b24884901829f09c61f4c3bf84d10fc6080c060920910fa09bc7b18a8684df005c23083f90831080e11f8f630c2505661f680512442480c14f84e30fa6134419782f320860eb436e92090fca09bc45a815904060ad40608ff12502182c3c987e31d82108c499893910aa242c34081f5051e243a1f6c7e500a24884901826f02b20a7c4db84e309a2040c8cd839717d22bfc2b48d8680a307c41378159053e080c15a80c1104e138c230805107960f2442a8261083101461f689b70fca040c39f80b504de2edc02d8051158207ac82143ed80a21f94081829f09a2138c413871105de07c405a826f116a056410182b501820cbc20788551202105c1f687b515823cb410381eb10ba120c57f85691bc609fc9718f7087db0b4c60a865921ae178402d890d07da0fc2480c05101820ad4101815904de07c4413829f116a103c42a84d109c624043f280b5017e09bc0ac8203065e0e4c8b289050fc63602480c0c1056a080c0ac826f03e2209c14f88b50fca0144207885509a2138c38887b5158207ac241889d95fe15a47b7440f85aa098403c840e80a31f9413788b5053e080c0608051042a098443e8da30096103a028c0170fca040c4138711016a02fc137873f113a27fc0288395176e01248bd40518fca09bc45a8159053e080c02884830092091432c840fa42e3792028c2d30032004c26884e315fe15a46c0840f0cb23b04028489d8fca040c1979105113a0904964489d865e441416d48559216249c42a86f1182a46d4118893490bb2c2c59884a1164d2156489890b0942249a413c7e504de056414f84e309a2040c273882709064aa45c58b85173e15241ca8b050ad2300a413c1590e7e09bc14f84e716c224e449b80c116fa13445c284e31716040c05a80a3061a07ac8cd8ac10f2a01245db8b0501ae20042a58865117e43fc5cf87c3173a1bdc255c51909551f961378159053e080c15a873f01820cbc8f882f51e8621740f886eb0e061c3427181090756073c1db912d25fa08b492d87e5104e20f65ce8b3706c22d82413d1b517491f960f882b505a60a0c3f28b7d16821d5c58b47e58fca2d245ce8b0517262e2c03886730a323a023f2c7e50eae2d2c3d588268fcb2c745918b1b0ce61eac28c8fe08f6b249449b890909422442137c26f03aa02ec0b2844723e109be1378bab116909be02e829f0e7e0304197826f016a02ec4b08123136e073c1ca8bb70842142c28684d109c61ed423087e520863fc40248ec11e5a4a023f2c41910fa176c90447b5809621541fc426f865e09bc08445d587c23c6c44e43e19c823c6c6ea426f865e0bd438687030dba3d0c8f88159053e0fec39f80c103b60eac0e781d5076e497497e916702421e3c41e84d1219609c457f8be91fba387c76581ab1f51056614f82030e7e0cbc09387e50baa24043da815923e20bd4137885d027a1c341d592fd1079056648081270e7e25840ac81cf07c11ed63f281270f6924063f281270f6a17541018a6b03b6040c465c127223e29ea42ec4e3223d20f64b0811d205647c23dace710c4f019c05f91f08a7f108429f45d5865e217441e870d05ea48242ea820b0fca1ed409380c10c4e272c16d839325520904560899d0a7e150c3ad8b2c8c4f0cbc42e883d0e1a0bd490480b50fca049c39f832f05b60e4c95481030c4d21763f28127053e1cfc0608261183247c427180bf0a8a019c6098ff0907b0a7c41e84e70cb120f65e187e5824e1f940ed885d107a040c88f485d9ce2215e08191f0907b1cfc10182d30fca076c1d581cf076e20f4093925d024225848b38425149247c42308077116a1a7c141921710ae05347058e1b0d7e386242bcdad191236d23f2c1270fca215c45a885d143522d6738889ba08a47c242ec7e5024e0a7c0608ef090af049c060926307c30cbc08481270e7e0cbc05a904518260f8495447e5824e1cfc1978709243e3d0c14180b50fca0564091850d0edd1f96093832f243e39c410387e50506086c7a187090f6a030450d853f226a108439d89cb0ed216f442acec120851f96271829e8f6b0a7c271805d00b2109c06081270a7e286c081805d00b229ea14fc29f0fca1ed44d589208f6b0a7c3f2842700ba016410180c1065e1ed4213853f00ba016450d883d820629ea3dac1db10ba29ac2a1921f09ca2bf23abc22f23691286117930d064e1bc4465449f8f6a283a1f8cc8f1942)) (q (ReplayFast.packedGroup 6 0x7143a58545034a02fc1dd879503462a1c0f6851904822c8415bc2cd08b23e249698f7e84831464389823d915621ec22c858883db08b45c58b1b13560b3445482c5261a07c442b41c5834a02fc1978051001e0c341dc81d5038a056411680c1127a2d2c5bf893b173a2c8c120823d150e2b0416691f103e246d20e2c32f061a0ee40ea81cf03b60a4c9138159160e2c8c5c68071057a116473092d31cb506961978051001e0c3409e83b8817f0cbc028800f061a0ee405f813d8e0618c205fc0bf065e0144007830d077207540e781db0182069460a9227027a05660818f42827b176c2a283ef038a18bc58e40bf865e0144007830d07721c34318400f80a21cfc060832f0906182c9548395001e04f405a889b14d6056430e80bf0e06480c1a784d30fa21f34273854504da07b48828b2f0c7e29320f6c61d04da2f4c15b85b703da033c340828c817f05640288569017d13ee4908923004d071631b8b95168e2c0c5bd851900e207121f7cb7d173a2d244888b210a32071615e8e5c834b06943118b92834b069458e8621163d06963158637172102fe0ac813d113629ac05a800f0c16030419780bf0e1a069490440bf801e04f444d8a6b02b246445cc861d25520e543058051065e02fc17a86df0c2e220c27191bf20d502fe05f848300a2138c3e98afe817f030430592a9001e04f405a889b14d60564384832f243e3d0c02881a50ad246445cc861d072a120c27d8103056e0efc0f68763017e395c0e240bf817e0fbc5e245698c3a412a27dc0c10c16003c09e80b5113629ac0ac8709065e487c7a18051034a02fc30e8483173241cc15b9297231d0ade30a8db30c2d069630e8483042a2e6486785b51b6618520acc05102b2069409e889b14d6003c95483950c16120c15b84fb0ad120ae34991628cf3325493c926f1e1115a603b906a89f7118c268921d11390ade028815915fe3d0a0d2c1db0f9e0efa0acc13d113629ac00792a9072a120c39f80c1065e0adc88281a50ad205645af8b03172e2dec5c98b890a9a2a1c41541598ad2069409e889b14d6003c954839509061cfc06088b509f62d9433c890902b22e2a45ac6ef0df22df227dc051090606942b484fb0fa60efa27dc0c10e7e014424192a906fa0e54007813d113629ac15b81a50c160cbc88284fb075e27fa33ccba1126e2e344158b9c8ad30694197813d113629ac00792a9072a120c028870305ea22d457f44fb96822bec59e8b4d16962d1c5a286f90a9a1e6c90a882b11762d24430880109a62d0a0d2c32f056e441409e889b14d6003c954839506fa182c24180510e7e03040ed83bf0f2a1f4427d856916822bec5a68b49168e1be40d28b0d03a222843d792150a9e13345a14569865e03041be910509f615a45cb8b7b172623ac5438a7e8ad30cbc1be910509f61bd41be8569173e2c240d28b25045e0c9c0e888a1217a035c2668b868ad319cc34988eb117a225c16186ce89f72d8c5d08b4b172a2e7439a86930eee13ec45d42b7827a226c535800f25520e54305848300a21cfc15b85bf15fa2c042b481db077e1a243ca8679167219d47ac4679960a19e46008df4960b2cec34988eb0ce64d0c367456981821ccc37c8545040615a428c8f548ad32d8c5d0893710562e747ab84d30ad120ae3d0882a96031cfc007813d113629ac30582c315f92bfe08183be856f04f444d8a6b001e1cfc1978b350e1a0bd4081832f24120854007813d113629ac9548395090601441df82b70fa222d639284d311390ade02883bf03e2030439f800f027a226c53587330c162a1c57e82b7173a2c8c45a8b38856f1e5463182b7057e2c2a15bc361056e2c4257ecb3d16960d845934a878de21bdc5ce4a7f8fd21c4a535c1d52435226e5d5889a916b0adc3ab489b9136058c45a4a0f864e392a4d5c63d03a1226e44d8f43229e411244dc00f0c16120c028889b077e07540ed80c113562de45a08b7f17021e6c4ffc2c31a9926ae1df81d503b60cbc08191f105ea07c401c87030e1a019c10689ff169626ac5a249ff941e26ac5ce8b23172a18dc4ff4a0f8bb62c6c5c589ff857a12824d5c5191afe24263d6879b173d226e4a78909027a02fc44d8068926f2e34583854d1741080e5ae820317192446582807116912426197894f021122d677e91f0913702ec0b4413da5520e5439f813d084a2eac090484f97e6388413b8df2827b2eac09e4405909e1012415c7130fd243fa2edcb8b171218dc58d413d8c161cfc95483950242047400a8079065e258417a870d0e061b7c060809f0a1a47c42ed8503001a3d0c24180510d3e1a0409e81db00d2189e230906a827b0efc3e984e3099a16a41fa861b0cae103c0348e631b32175471991311cfd003e95483950c16120c028873f065e049c45a81db077e1f440078961023a048417a84cd001a005421285030dbe1c34271869f07ea186c32b8069027a103e63a8c6c801f22d40ed8127126e016431384231056019c004800f081d20ae06088b500a2076c1df87cf024e189c97689371056226a313c32f00a222d40ed83bf0f9e24dc4848627220a1a042cf8910921322d40ed89371212189e09390910c4d242602888b503b60efc2cf890910570cbc8828051116a076c1df87d1041a138c41549098ce20a2a480d1050d0922d609392a9072a1cfc45a890112c2) (q (ReplayFast.packedGroup 6 0x10ac3e08a49166f0c3430b8978966b002c00483f508de42d23c4d1470022002c30cc1ed085516de30b86190b6e1e2434f4b31864242ec1d44b2f8bea0a0c2f749238672248a596c7370dfa1efc3b4438d871a0b0c9a34b278a762762592c31d17612c8e74c8da5029a374258fc73d0edd2c3693b8256919f0ca44678b0c962319148f54b0d8de21c62585c3250dde18dc38c4b09838603da583c39305aa0f02582c4591a81216e42d880301e1099e16a8266849b03c485f824c8957152c2554b03836a01c471f4b0181aa03e254fc67f153d2bfe0e080f095fb14ec2f942c185820e041d44afb86660b5c1dd4ac183aa2642543c33305ae0ee2541c32b077129fe1c982d3077129ae17d82ff075240e415d4a65841a0bca526c323075240e45d84a238d221e7479886d2942742cc1fc4a0fa1a201e24ffc0ab014e236207dc90b122e07e4499400f81f6003a4f7c243062527ae34d82430d3d25b65e8862918d125266288617079e009a49dc31325fa416c11f8220853f199434d415981b60a7a033c15900ce379a49bc35d165124964ce89cb15f124862138af880eb01d46798925148a2482491c2370ad101d603a808919d101d603a8921829e33d203ac921199a01fc0458cb100ea33ba490c0a315d124462f191d2893b13fc28085e307b6127421289cb0c0e16f400b83f6921b036c1d19002891b272c24690090a85109e27f84270ba1242628591e4920b0cac199822691971d643af899c917f138452148b5a5622a0a44ec70905e9044604a84f908f63bcc4208845100a1fd4810811091371ce44b64883861a0c1c1364865886a1a14341874b0b7e4d0215fc22f057e4c3242ec6ef235d215e05d91f090ab0e540cf48438cce40d4374449788f60f14291886710d620b44218661092e2bda427c509023d1576237855d0a1d20f63e3878c84cf0ccc11b8266904f04f464d47b58a0a10aa155c14505551ea60a2819a8eff013c30883f68e7f084432b472d88b6182481245338a6e14cc29d89ea8d0f0ffc76b463f886a31fa318c46108be0a8c8aa8c2a80ef0a8c72a8261116601dc16f8009002e495a311d031008e0b6c92892fc8c430b341678b128c2b27bc8dd460b8f7e451a2edc7cf08c9162619b872c8aff0e5c5244121877a284c1c881208ad30e7c938454f910e428407c4455838611548b4438f8a9e0e3c2bf921510ca22fa2a2c7c3077514763819204822b045445b451b8dde1c6224fc0d508ce02a425687a901e9120e3bf89a48853189453943f18822118a1f7cc55191a316217bc1d300e50af640d88ad03a10ade41d88a50e350a464a480090812381c3368a6507be11a42f1427d8aba292213bc69d0f19094e1298b210c7e2dca129c63d0c762c520e2c1c50f6e1ec45ce42418482369497c8e2a848309046c880831b55090697c80891c5d08f63a4899c84734af41e1423587921a142fb421384620952101c49f07e107b63a09014838b2e343d58b8a834b022c656415984ee09f209ed26f24f23502085c1f51a410306684807b198102fe06080bf0a3a146458b40c197ba2f7c28d8b22817f1ed458d40b5884e1084013406784ea09f2028cdad1d76022c757400f865e030439f8051001e0c341dc81db039e075405f82370476489c085810323e20bd417b825b041a084c3818067027a2cd405a8bb921f6213c1018733107a14643108b9a816b0144197800f061a0ee40ed81cf03aa02fc11b92270216040c17b91f1041a084c033813d018215140ac80b5038a07b434381a483db10a42118234838b24344878234834b30046f882771951056639f8051065e003c18683b903b6073c0ea80bf020647c417a87030dc2096c060823b047204848b390cb218e13a41fc9229083104f6060854510a9042e007832f00a20c340ac83b8817f0cbc028800f061a0ee40ac832f00a2003c18683b9027a0cbc028800f061a0ee40ea81db0182151405f83bb0f2a068c39f81a503da042c61e8c451792146c11e410b817e0cbc028800f061a0ee40ea81cf0e7e147c08581c5178d042e37b80bf0a3e0cbc028800f061a0eec3ca83b903aa073c0ed81a30e7e09045e0810b08b20b0c163858917762ecc43d8c15220a22ac77f87128483147c1978051001e0c341dc81d5039e1cfc0e2c2cd021707140858103120908f611e8a0e83db02fc1b1832f00a2003c18683bb0f2a0ee40ed822d03da32145ef8103064e0cbc8f882f503e21c34641863704a60aea0f6c0bf034a0144197800f061a0ee4081873f00a20cbc007830d0772073c0ea81db018215148f881ed1dfa232a0f6c51b023a003400a807300d2118442e41c59dc6258408e917f104d069605f832f00a2003c18683bb0f2a0ee40ed822d0e7e03040d28c7918fa30ec5ee832706be302c8828c7b0c6e0aec45482c5112e1164166824f0daa07c433891f120920a420d2c32f00a2003c18683b903aa076c0608545017e1cfc0d283631865069605f873f018206941b18c38834b02fc1978051001e0c341dc873f018206940e286370c560d8c060832f144a288c61a8c370e1a3b0417a41c58a3a0ada0d2c363177d02fe1978051001e0c341dd8795077207540ed873f018202fc0d281c50e9607b45bc8b7d162e1bb40e888a9112e0b3422c86d50e6619cc8828b7a83db0cbc028800f061a0ee40ea81db0182) (ReplayFast.packedGroup 6 0x94e09984350066044210cc05b0a0e38ea103c2070432009a10fc6bf0d663e3a0c1cb6706a20da45b1417b8922101c1ed416780ba140c85a406380c63dd20afc53d018615020a5c103092a057c24641318f0e444a031c09f23c901860bd9264807319fc2f5845b00c20fec03184330eb20a9c01e8217007200343a5814b05c2059c098856d0b5a04fc0b786211bd6369c6f88dc917de460a0b3c167029619fc33e845b0866087c01e8039001646b423085af02de0dac484905682cf052c2f085eb00c210cc3ac82a7001a10642d481318fb604c426d84cf08e9052e2198011001619f43e7842b026316fc33f867d0bd6116c03083fb00c610cc3ac821f007a00e400880290016003427a846116764794484825302da415c0988bef07ae21148108de110ca41bc23d8dab0ade36ba098cdf91bfa37ec2b780c196a62cca031ca5d0866116c10f803d042e00e4008800b001217ac33e867f00c603042158131206201cc0a2811b029605bc1b583b906162cec484819a8297046c0be818302ce05b41b587cd076a27bc5cc41318bc2030452e843308b600f410b80390012176433f903120b24484170916d027e05bc3e68b988183018c21982170bd619fc65d807d00f634f48908d0280c7018c21e806107f60044014800b0cfa19fc2df8c41108a4084060814b08f641ba060c03d19a5018e22d803d19ba116c2f58d53086601841fd845b042e00a433f85bf0872310442487ed0292018c13a8131018244846a141318b7e00a403083fb1882116c42088050cfa0044005800900e610ac0b884f50262242476e4a5d88b617846bc803d0bc2338452e85eb0bc21d2c2df8b3b1aae052c23d8b4309ee360252ec45b007a00e42f585e10e9616fc70b8db11bfe11ec0a68b4309ee2cec70e49098e7624224b6cd7d198222cc6a147898d8a35323b1d06b22aa20fc121891d03a60cfa0b3ca5d02ce3ac2219c45b0ec5100621a9182828713241fc40618072085c01e845b00c210cc20081430ec7004400587050e721daa0a1c59b0f96050a129c12714f6142c89d414382de094c09fcb230286051c09f8dac880310cc01e876308021e241ff8b4919b11e2601e85eb19ad100622f840108b600e42f5874b0b7e35b46508d5112da35aa3b1c76308be10045a54763880210cc030845b042e17ac22f87890ec635aa3c4c2170072002433f878905b640c4835476397ae135c3b1847b1aa114864f590cf0d3510062198061007a085c01480090bb217ac2f0867f0e0a16fc290840116811e262ec85e122da090c59a90ce880315b43a5840100fe022c65d87891a79100621784031882211481086af0802337c0a593368803110c200807f0116339466a88b3195d2d06290842f086601842b6803d007200a42f5874b194a324464e84f708f6100c8e5478985b60a8c170916d0f9e16245eb452188b600e4651843308b6085c04486c50d5e34246bf807f011635f466093311a8510ce030856d08b600f401c85eb0bc219fc3a585bf0f1210cc2908d791aae33846c08443080110ce3c480390012178421947898022002c33e878900c215b422d803d007217ac2f0874b0b7e2d04290ce171b6237fc70e84f7086a11ec2908af69683117c5a0440189ee10f4029814b092d01862f0840100c214a25a0cfc91d7e3e6c7e6896d829611ec27b8b428a53118c6b740618802116c01e8039001217ac2f0867f00c210ce653808900fe34348928cc480c311442198bfb1af2329c6ab8ce11b02014c03084f70ade110c24b4401807a085c01c80290bd619f433f874b0a522d344b68b3b166a10045fd8b41193a022403f808b0d8a340c65d8d3d266235725a0c42f16823244652847b09ee15bc8e54b4180c201fc0458b4109ee15bc4324b419a8a330c15182da92db14a42f5896d08061abc6ad496d8a52114410f8217007217642f0867f0e0a2d048f5845912d92d065a0916d22aa0b6c8354b4d8a52116c5a68b5896832f5c5a28b4096b31abc6be4b4d854e17642f0867d0d362cd44f58616966b002c33e8b35235a1cec8f245298a52116c2318d6a8a5314a42318b4b807a336a294c45b007a004400585eb0cfa1c1429484a508d610aa5a1c43510e22bda294c4630a512d065a08629180a30941b28c4a96832ed45de836517951d8e62e8629179d14a610f8217007200242f585e10cfe1d2c2df8b4308f62bdc42290210a522f3c3b1862918ba2d2431c87cd16812d26008800b168e1ce48f2452988f610d44cc8ea5194235b40a58528968f002425883f4968b1f342c44b438bd635425a0cbfd18460d946234b3b8022002c33e878988561ce428291e48ec72f3c31e8c5e8c330b8c858447588ea479222dc7050cfa002c00885d9139610aa153c45b0e6e087c01e82170072004400580090bb219f433f870523ca18643c4842b0a161d8c524857f12f20c341d183a1054e465416c840b20d51ed603e8d3c8ec71d8c3e18b3a8f131cdc01e8039001a1e2222dc7b50e6e087c10b85d90bc219f433f870508b647923dac67d0022002c39b87b523c92cf6170906a88b71cdc01e8039001a116c3c4c78b22823b243b187c325962cf222dc03d007200440058b3508b61e243b187810f862684215850b167b05b41b54b3b82da40041b547898e6e00243c4904d07460e8415382d920d5116e008800b08b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375c2b2c1d312dd150e05382cb14be2d4c69d801105a640a469786bf08ae14de97f8ca8895b029c5618461213d0dde1e783cb0c950a3e0548a9082bb07e456b40a7814e1eac69d40a79a760a3c0ae874906ee0e5c05383bd13120cac51b835d1421120600c833517d50dde3d58aea851f0a3c26b815d066e029c3a48b5316ba0ef41cb899d0dfe0dce2708bc483f726b44cb897b03f625d2147c15d066e029c3a48d3b12861e62123d029172105761658d3b177a2ec4165815d13ea22fc16584cb1496135c5238b5307a6294c2298b871306139418c849f11c105760ae8bb083af0f241e680c30a6e2efa0aec2cb16a634ec1e5834f0c3a1ec452784d7099613942708a471496238452183d308ce035452984530c722e1c4c18a57095a0c9411888630c5a0b1430186b504a9029e1658d3b048e2ef4165824706ee132c52580a70b4200640e6807303ae135c69d84230022008c147815d01960d3c90185ab20d63a242b2428f89ae291c0eb88e108ce1bdc0d18d3b0a3a27d40548753051d029e12382cb06ee135c52386f70996292c0d1891f0a3e139448f8a4708ce2384053828f90b61202123c3770e92108412384d703b2150c0ec80230022076c06380690842074c08f8a7b0a3a250448b900106ba246a123c3770e92091c1cb8391047a28fc381835d1431091e1238377066e0eea123cd3b0022091c5ca816121e21592123cd3b0e921e641d58377066e1d4441e87910dba162443b8ff106260dcc47983371a761084012801100320f2c169828f048e18e4380822691e7108c012801907961a1434082d30c72091a43bc421030a23ca3a8c37708460f2c3a882d30d3a18e434083770796108c3a882d30d3a18e401282d7066e1084008828f044e1c0c17a815f10ed1d461bb833706e71d441b948778aca34ea3ccc7b1158d1d46211868506ee34ec2108b650e061c0617a815f0acb1d4c3a88d7a86e70eac1bb83370e921084011920306e626244d781d5039604943cc8701098a16242b28877250d1e66210801100461e624d7c74906ee480c1b9898906c11e66065853d02d90dce4e2837314310dde69d87ab0f310d861b0890f06c626ba1b0c37706c2246a50fc1270046108408f8a1e968316ac83547998596296c69d87990e922bac69d8939169a2e3c8008363146d1e660ec8b4c8e9334ec3a48798847b108c210839104791ece1628c1c8f331e7c3cc8ae68e931dcc69d87b3175a135c5dc8749178e28545a983cb099613842728aaf14fa23fc1e9831b15a618e45a08ade8e93135c3a44bc78f3234ea5dcc79915312eb63cc87a515852d061f3849e8e93108c210801100461394381899d0e920e448ac8bb88f670b2c69d879914bd0b2e69d82cb0ee62d02165c3a51a762cd43d98aef1a760f3c1e683cb178e114c37f8639134641ec56f8bad063e0b2c1188a3b0c52132c272837f155e23fc06a90c2978f1ecc5a98d3b15a62eb42708a7d07a6135c54c47b38f6634ea5e2ca8115ae0f4c54e4bc387a62ada5dfc70f094927fe50280ab151102964ff89fd014a23a25d9cbb517652e8e008802309ca2e8a5dec7b1149d2eee37e8b6a975b1ecc5d64bb9818e14725c7c4210046048c5c7811e976f0f3c1e48f78976b1ef43d38ac696cb00940088b6504512cce3de8b3297671e945314bb1966a34ea0fac3cf079207cc0fa8a1515a62ebe38685f68ab7036c2ad819e97570f3c1e48baa975b1ef45614bab8dfe17da5d2c1b31da521de21080250032008c2b280e921520c4c7f888769747135c0634ba1a10a080a33ec02500221c1433e4b9f9166080a5cec42317370e4c7b24b9985a640a41014b978ce626e25cac01100d12e468188202971f156c47c4b8d8022008c06284d901991eb623084e108bd1e5e1df8d3b002201a44b481af0eda1e5a3cdc423079e0f2c5b8869d0f360ef224ace4509291e6e18486168f2f1e6c3d68ac70f2e2b0a3d6c7a10f5a2bba3cdcae715d61e6c55f42f780320bda17dc79f159d095e508879f1431094612b82fb04a126b64d681f303ea28225c3ca5f1a760f2c59a86390f62295c52783e70996292a28dc3290a352e1621183cf003e1cf452c923897070b3c4e64b8188461a74323868096ff41ac23083bf1a76004401181db035e031453d89410f3e24e25bec011205241aa5bdc99914852de61d090a496ef0c2481e4b75879e0f2c52b812f13052dce56d862f15952dc621183cf07962cda5b7c33307752dae39b899c96d31bfc2fa4b678832261a5b2c45304412d8e56d879f15c52d86211868505a62cd25afc3cf07920f3490685f520e92d762118421066e4cbc1de4b5b80320b4c8184b4d969a2afc3d58ac296b3108401181c926052d4e1e48d2a969b1ec43db8ae6969727143cf89bc96772cec3d387b915d52d263cf89ec96831e9c3d98aee9677298c3cf8a5a966b2cd452f87ab14b52cd63dc87b315cd2cce3dc8abe96472c8c3d587b31272076452d4b23927a2b9c0ec87b914bd2c1e1998b068933108424c856694bb24d41f3892a921318741e783c914ba266c319863d1596242456d4a5d879e0f2431286290c3e267c484899693df1894314899e92131bfc59747878476186a33ec709044d16be00890f1077d12564cb863d159d123621185e1267111d61938b0c88b744b495944338a8e12fa153c6f10e25) (ReplayFast.packedGroup 6 0x57a07bc10b014e057c256824301ee14dc3ee40f78216029c0af84ad04860b7c39289830c3a029c3ca83cf0796267c3ea86ed06463fec38a865d1156132484184e3131e234406a81c101ed14de39280a68487029c30e8795002214dc3e887c9133e269c37685590a8640a412182d311a225dc19488eb0fd21c522acc837014d150e053861d0a6e1f244d383b7079e00641e5820320620a8c5ad8ff912ea266c33b868f1b1914de05383b708c2264c22c854316b614dc22382028a8725d433b8d708a6f029c22c83ad076e0ecc3ca801116b60b4c101897700d214dc4bd835d12fe0d244c4872f071a269a29bc4592412215c4cb88d10ce6070c78e44ad8216029c0af8423002243c47448685095a118429b898316b60edc1014537814e0e941b487dd240625ea256c10b02be108c34286811d120044878861d0a6e12b44c14537814e1e5415a8b5b07660edc3e887c905a64414101899f134e25dc4bd84510dda0c743f744ad814e0e941b4835712f625fc901824d93121f52121c0a70f2a004422380692052215c169897b12ee43e43f488ea842719cc7ed415f82be042c05381d1906e067e1e483cb13322d9a0afc10b014e1e5415a8423079e0f241e5815f03e2090c338819f0d0217d40fa86eb106e266420c8a79064e074445482c5112e1b3c3458613042629d2121c15f03e2042c0cf80a7106e0f240f883c30796266420c8a710ce63622112c8370831057e21180250022090c0af822504421a145db415f8216029c41b824302160ad41e783c900320f2c0af903105462d6c4cc84191ff2290c53a8909063e08c4127881310a60da44fc821b14e21bd433985ce82bf0a0c223810b014e0f242568421079e0f2401280110b3e09342a09051044e057c54b851d0fb912b625687550a6e37ec7cb807f1cd114de1e483cb13324bfc65144ad87920f2c6ac88070a6d093621090d2848734840cfc63308460f240cf82430786242434242438c522b2a0fac3cf07922da20cfc10b014e108c21083cf079200441e680230796185c3098311061a090c553869f136636540cf82df0f921dec3e386e9092a1c2c1e1853d21e22624864924b143618f449c410b934607d4569824d095a418c12681f515a6042c5738543134512b612681f515a6042c57389a3095a150e0fc9203142912b6842824d02162b9c25684e11586116468d44ad849a0f241e58a7d1a32117c840424d83ea042c57389a3004a00440f88227044a0cc438182f5095a028c15a87250596297c169823d077a27a40d18103045e093447f44ad82162b9c01281f50022089c1988703044a0bd422381f115a6268c1e783cb069e1eb4319854314be0b7c256928d15bd150e3e883b716b62b0c2ea84591cf112b611880a3056a0c7c12788111032221484186011fda2bfc47f81030862080a182c3c907961a447d5862d25fe388a0fac10b15ce108c1e783c90dfe07d459782358d0a17ba0fac1f5088e042c5738423079200641e5864f1d12190c22f8a7d15be115c6af8d511ae20f9c2a18aaf0e5601cc0738ac483eb042c57386ff079e0f240088023079617d432786432406117c53e8adf142a115c6af8d1b07ce0b9c5578cdb09a61314065410b93460ad4193810b060a1e540fa89e9045e0b7c16d863d0766441450a881716ad07d618289a3064e1c4415a83cf079618f40fa82d30faa3fec56f8231102e268c31e8795064e1c6a0fac9a30c7a0c143ca810b064e0ad421183cf13821a140fa84ad046a1bac58644ad860a0b844d184230d0a27040fa9121002240a431e879502160c9c38882b5241a1c3425687d30ab22a643788b0c8ab313640eb88ff211e24f2256c63d0f2a0c9c1e783cd07963fec83d8adf147608c4986835f103624f44568a971c962a62182c10b13460c9c38882b5079e0f341e58d3b05961d2452f8aef072e0c141698ffb169a2d844e08adf0c7a08c40fa930d103622b4256920d0e1a456483d893d06be28ea256c423079e08d4375871883eb07c40fa430593d21d2457784ad0e8628ec1c382cb14be0e5c3c889a3045e34ec1938711169a39242ac863d12de2abc06b87b30609042e4d182b515a6042c4f4822f10b9042e4d18ad30c6e1c4415a83cf0796042c3ca82bb1152225c42d822d04622b7c30d8ffb0d161f5436782d30cea270242dcad313461c4431b810b0f2a0aec45482c5064e0ad412a410b95a6268c1e7802500220f2c165874914be2bbc1698ffb0cb22704112810a895f13fc25746d1829a1b4211ec39704791b2e2b68bb2843f1b2c10f43398672243215fc63d057d15161cb854486db0db4494483d8f4e32323d8c59510ed146e31a851a8f371f3c4fb47998dfa2d123a8c39720c9029e3a580a68e9f13dc4ca44af8dca12ba059c033016507fe01a81fe8e0310d48ba46d1887645da35fc43d1b251ad621d930a8c9710ec3a7462d9f6a3eda301c3c7251512b605382b5095a117c4d1842313d21a7411786030c921914573885d15a5180e05382cb14be12b4914879a895b029c4d182cb14be1a2c21183c9079612b433886850d020b4c4f4869d0c722b9c193863d0c06115c53e86450831180e15a86d1112a205460e44ad895a34ba2a1c20302023282256c0a70a8627a400c88b3095a0b2c52f8b531a761afc22b92ff0c062e540ec91df1a1d180e6d08e1100e2)) (q (ReplayFast.packedGroup 6 0x117c32b82430e4a0b2a1b0c23901ea042c21180f70d02195459a8d3b0fba20dc2d68d0f195202246b84277847203d4085825d079e00641e583770c36193459a88b308be34ec7748202847303d4085825d084603dc34082b50792004481482d705a209dc11c8d5884ef108c3408ad314be27a4182869d04ee2b7a182c2cb0f2a0f3c1e583770c361934573868b14fa1bbc191824d88ae3b4211cc42301ee1a04008902901ea0b4416b80690216029c11c869d0d3e0ddc32689890fba117c121836906ae27c45108a3103ae0f4c51242438486290a11cc0f5002240a416b82d1084603dc3408239021609741e783cb0c36093452b82778d223632126c3cb079e03d4085825d0c36004481482d705a2108c07b86810472029c3ca801920620ad41c083570e4a1f544c48a31146e28cc3488a23149a020c7434239814e27341b48357138e27245d3824c8217108c07b86811b12108c1e583cf01ea04bc11c82d10d3a006481882d701ee042c3ca868104ee2b4c5658a5313be1a44742807112c60c1490b8e22860b00440348115051f0d5c518427787960f3c07a812f056a0f243398adf13d2288c34884511f560c1422392d8847303dc21186811b1206660cc8b971381066633b867515a5042e1e583cf025e108c34082cb014e297c5698adf05ae0b544e089e90d3a19d43488fe681ef03d421183cf07920f2c07b87950596029c3a48a5f15de0b5c16a83970d0a042c09785ef0d3a1b743c6410b88460f2413086470b7609da07bcd3b01ea0f3c1e48011003203dc41b823904c21944323865302be042c8188ba121e240a42fb86eb0332090e22b8d70821703d421182d10d0a042a11cc42304721a146c44239906e03d41e480110032084416b82d1078607d43ee903121e216b4733419994f229d415a82d705a2290c4e883230d221c548ce86ce81ef34ec33880f507920f2c41b80f705a2042c20c899914fa19dc4d8410b802203d4168902905aa0f24130865102be16ec3ea87dd17420e842c982a30f2503de41b867101ea0f3c1e48011003240c408582610bee1c340af8ba120520b5c07b89e9139a0da44e3415f876e3ba2085c01920620f241e1844704224b9c73340f7803240c433880f508460f3c1e4821105ae0f0c2fb85bb17561f5477487dd0c8e194c842870d0b3e164c34e8ec9228203dc52f8ba512dd03de1c784570eaa0e240388e7481eb0ad4008810b014e057c30e80f704860ecc1db83ad0e4a421407a87d3051e0d840b2844721e240a45ad82d3131212040cc823911f6237446a832717ce0e1c11788a1217a0d7406888d9032e441c17842398472222c55f84ab88b20bce0e18d0684730c94181822f13b627940e18ae483330b4c5ad82b50e4a0edc30e84210046049411c8199045a0bca240c3cf07921bac37a86ed0bee2b3a179c4811116034c4b5423991e223545f288cc83330b4c5ad8725075a0edc1d9861d056a10841e480110032008c82180d1033203a411c853d02d2028c06582f30dd6120411788d513aa233c4f2448191162afc47d896b036a430211cc72509864ae4385823883331c943e983cf079a0f2c8fc819909da499c3be861b0dd21c2c32c41658032080c8188073053606348fc8165127e05aa1b0c0a7076e0ecc00c8b95040601cc5ad818d116e0d82147c15f0216029c1219085076e0044240820300d200440af90850216029c12183b70e4a03dc07a87d30902080c1d98421051e12ac880810993120422255c10b02be03dc12180a70e4a03d43e9828f076e00440b28169088e43c4255428f856a0f24842848101ea029c39283ad076e0ecc30e8011017a03f405d82031406410c22390f1205240040cb822d05a60a3c95c8239071e1bac3208abf13ca25ac22b8b02851f0fec1474109821205a406d926489571c9421083c921a649d4249823925710a3e008820300d2042405180bd220e065c1c784d1071212ac37b828e89572a245f289d4871f28841ae89f8851f0e241478aa117ca275a1c4c94d06ba252a147c0d7051e12ac55f428f81ae0c9c5f381a7115a152c1c48a2c81eb0ad41e49085014e1c941db861d079e00441e587c90b2603d427184cd09b24ae432e82ff0902186c3168203045a111c87882390dd6029c3ca8fc10c022aac54a838f12d503d605387c9210a1c941db83b30c3a0ad438e82ff014e1c9430e83cf079603d45758fc1045a08c430d8ae281eb0c94053859f0e4a187407a828e85ff108c008801911662e6434f428f879e0f2c147861b1ff208b44f2825523fa23aa147c0a70f2a2b6c29b868f112a229c36740f58e620c9405387250c3a1e541e783cb0dda2f9c5868fc1114222ac0f8822d05fe0c0c11887af21061ddc07a868b014629a430d82f109aa0a3c506471d814e0edc3ca82b5079e00441e588fb12062f9c45088a90f5e225c47588d505a640a446982030cee0a8c3678ff90d1e23da38cc8d51ff223da31bc2d313b518b606d88548c03222c57545d58d222b8a2e7c1f10ce217da2a1c71d0dd112b60e080d581aa4302121c24302be042c05383cb079e0b7c3ea8ffb0cba1f7407b861d07960f3c7fd82b509c613544c484ad14b6295c523823126a512b618f8537107612b417f837f1f8228da29bc8a5102a2f9c12a823115b512b618f80a70f2a0ea40e0835711b9090e08580a70e4a) (ReplayFast.packedGroup 6 0xe3e23f8a6084cf0e3c133810c871f108c1c782110d0a0d2a1c7c4230d020d2e1a580f525410d2e2ac82128557343c6bd8d831ab22b34671429596e6187c3128ace842704341a582cf14be0e4c10982ab071e118426487c905290e3e15583cb01ea108c1e484190ca60e3a155c3cb079e04341098ffb06960b3c52f82c7138203d422f8a7d23ee0f241e589990e7e099a109c10d0846084c11b80f5079e0f2c34d86170556191c22f838f8d024a821a5c213021a08dc07a842306960e3c34d82ab14fa115c6a0438f87960f3c0868ffb15be0e841a580f5042608dc1c78235160e0ccc75482a8871f1a2c1e783cd0f2a1dec37486eb0e3e2b9c31287131152225c367867125410d2e2118213021a08dc230845f055625e4264883705290aae1e783cb071d0a5611b8019004608d4583833303b6074c846421381ea04341e783cb1ff22b7c109868f16f22bba109c10d046e03d410982cf2522297a109c0f51a95043607a8423021a1a7c24080f70f2a0a540fa821313d22b7c5698aef05861a4c30f8a231f1a115c32a8a7c8427108c14a81f50d02043434f848101ea084c1c482ab15c627b42dd8ad6855703d4211810d0d3e120414a81f50d02084c1c482ab01ee1a4c7c78673069620dc7c3434b88ae470c32a8a708557278c4ef868f0ac9084e211868101ee1a7c07a87d108c20aac2ad89db13c6277c347845904250aae563853713d90a5608680f708461a7c2408019206203d43ea87d3052a1a041a582ab15c627b456b82c30b771a442b242ab8f2a006481882ab13c6277c2d6868f0ce63a1c7c780811e5d0aae39882ab15960b0c34985658ce63e3a155c2ab1176222434a82c30f3a399456780710c4a258c1c681d301063c2a1a5c0f70f2a108c34f89e915be2b4c57782c30d1e187c5118e65010601c42b28f0a852b108c086869f0902006481880f50fa60d2c4f48adf052a2b9a1a5c10d0fa61e54211869f0902006481880f506960df411e83950e1a16ec2fe8ae3052a2baa2fec4810bfa259c16186930c0301c473245fd8e620aac45e882105863fda2ddc9ed13ca278c4e3868f22a6166631287e921f10d2e19985ad07710a5616186910c4a3e34732865300e2117c7c38457010625540e98f0a83eb19440fa410d821a0e5c1ce83a3003240c407a8389052a27344f4835713910a5614a80711c990a564b7895106ae25320cccee11f0e396c7c08179052a251a086c0f508460f3c1e5810d014e1e540cc87c90f8e11841a5868b0d3a1dec11d86170c3a19343238b810a82166416189e513be19cc608919d0d9916660538795079e0f343698f850dd2225433986eb114a1c4c567454188ae1164536434b821a029c0cc87c906961e4c76486dd0a82166422c89da8a8312042308541139216ec19982c713520d7453289c68697120407a810d014e06643e487c708c20064818877d0b32276c4f289e308b218942fe8f871cfa0b1c040807d13523c7c1a58e128bfb006481880f508460f3c1e686011cb639e437486ab0bfa39ea300c333003240c407a85bb0d560b1c03e89a90c020d2c1dc460188460f3c1e68e0f1b6e398a2fec5dd0d010d2e00880692092054c939834b138e0d744e445bb81ea35022ccc4810ab711842a042959ca20a547a94541803240c407a8011058614dc55d86911f0e399403f808300e237dc785895f039601a229bc2c3160912061e783cb0f0d06661c48199021a029c07a88371a02350400c903108a7020c65c43c184760e3e326861687130b0c5c1421f8586275a0ccc10d014e16b407a80192062043405388591ea6108c1e587dd06ee1a7469f80a70fba0ddc0cc885901ea108c10f81f50d020e1c2fe86bb1f1d0e1e8e18f8a843f0f24008865520d6468c814904907fa49cc4fc83691485043600c903101ea27a40868235043e0e1c42c823513d20b0c21185ad0fba0ddc34e8adf0d223e1a1c3c4590b5a2b0a10fca5f058603d45d2896f1a0207040e388ff0ab62b0a086c9e90586006481880f5066604343e484611586116472d807112de0ee407a84210022072c49e80690a8237bc0a78f7e821b0ccc4f482c3003240c407a84231a760f040868ae706ee114c34e8adf0d021e4410f86910b323e1a086cd3b13d20b0c3888b4d03b2074c5918b8f12de287c0388a3b021a38da168c30b05a10d8652789db174a257a0dcc31d037246ea188c3cd0796039c25f43058842008c092915b02450b46188826c85970044560806885571a548b1428f851e07040e18a4e851f23840e388f084ef00641ca8393028a25cc58189ec84870aac1564239a062051485242358596029c52f40f7814e1d2457740f581ea0f3c1e580f70c3a04bc5a982430c3a097411c862514f208d4573425d87964b92121cb5307960f3c07a80f70c3a04bc0fa92e50c3a08e430f8a71046a2b4a11ccadf14ea08d608580a6844b18741e483cb069e042c41b899914ea187c53841f588460f3c1e481f50dfe084411a419988b22aea085c3c90796089207bcb5301ea03dc11c819905a20b5c085825d04c20ad4121842315a6297c4f485cb060a1a7456f86911a49090e07b82390332042c07a82d70ce6029c52987250faa2624147423981ea042c130842301ee1a0400c823904860b5c16a9031210a080c1db80a717ee2702121c2770216108c07b868106c2))) (q (q (ReplayFast.packedGroup 6 0x3a244e28f33194108e621186fd16d61f343cc821f0d360f3c1e686e90e5e2b1c55d868f0472193c2a08d7284732aec3cc82490cb62adc26786f90b66119c550421f96a634ec23b83cb0c7219245e287a5178629b20cdc0a708460f3c00880190796066c3ca821f066608e45ce824705ae0b5445990290d3e1a748019147025e193422f87b10405091e5ce8b6e84731e540538751090208e4123827716920ac43ca8239048e1c44053875100220a4c814879715f60a1c958429380320a4c8188711014e1d44199879508460f3c00f82ad1696305c57d828d072229641828b7e855b0ae47ad42478902029c3a882d5057a2d2211cc0a70022091c16b902904720b542408751058627944f689e3122a1a3c13082ac858712043a882bd9a720ac634985d484732d4c4de89150caa194411c42ad9e6e37a213bc3932149091e24080a70ea20ccc008801925260eec1df9031072a091c48a87ad256241ac4b4848d0ed9091e56d8aeb13ca25ac34782c30c0108e64dc83d31361087e0cd821f134e08e44c980a70f6e2eec4cf4239814e087c4d3839703361e548a38591014e087c4d39005128a45ac4c780d7072e066c3ca91470a8e08e40cf861d09c61384468899f0652069a11cc0a7043e269c1cb819b0f2a451c39b8b53130e0f4c2c588ef132d087e0cd8b53014e0f2c3d289930f3e267c3cc87ad099613844c7898708ae0f4c6af899707ce190c4cd419b814e34ec3e187cf0f9a066c30e821f134e264c4cf8459054e22ac43d82390346161c084c1090a9a251211cc0a71a761f3c0cd821f1326187422c87c3134e118421182390d36266c3478d72847334ec3e789930f9a267c15388a9112e11643e189a7079e0f2c11c82b50da61a2c3498ff912ed08e669d87cf132611643e189a7079e0f2c11c8ff912ee187c3498f86847334ec3e789930f9a267c15388a9112e11643e1847708460044011868b173a1a7c36982c712ea29fc5418335055a234406581c301523a5a10fc0a71a761f3c3e687c308460ccc123821f047612043268b9d0d3e0ee400c82a900e644940e7831109e1087e69d82470666029c3e784610f9a1f0c23b84230842004434d821f03460ebc11c82b120d601a481482cb22b6305c2b3825508ee18741e683cb03e2084427684bf01a209dc508854f11f509de15388a1110a09dc5048a0d0f3a271a13bc31d0a9e235448191a111ed08e600c8073224a073c188914a843f029c69d87c308461a6c1238239043d0956465828a8473006411c421f814e34ec3e184230d36091c19987cf08c21f3423b842100220f341e5820300d240a48ad8a7f150e305c45a8567061e0e440f8821100d612fc18284ed146a028c0cc8ab7157e281437781b883330f2c1e680a70f8610843e78567061e12fc2308459033209dc10f834b0a921aac7e84247814e1f3c230801100320edc16b82468337029c69d87cf08c21f343e180110032066c1db83ad04aa2a1c123c2d5048d09561e583cf04ce184c4d389930b76266c34784591fad066e0538d3b0f9e1f343e183cb079e099c30984611a76066c14a823504aa3e0c3618fd484ab49b41c342359196029a0cdc0a7079e0f2438288cb0bdd045619382310c560af412a41098a8e1524188898e81ef0f241e5841916f503d61e483cb212d029e1b180f7046a029c07a81090fba1c94085855882130d8c07b8235014e045407a81090faa0cc4392837504ce35048e18d488213029c07a836301ee08d42d6882709be441c05181150b26167c08484230032400428c8d490d020dd429b830b06120c1c3bd819b042601cc0cc84531a01146611a87951a861d5452f88ff147607041bf8b3089bf03dc11a85930b3e16b405380f5079219cc69e8d011a8635145668cd482130d8c07b8235014e045407a842100220cbc26f84e50b5a167c3ea882700d202ec08444df846a10841e483cb0fba1c9427384df1332150453690d314fa299c28c8f7e86c703dc41b823483eb086c0fa423d948e06ec493410d91d2070452340f7822a0cac07a810d01ee21641b140f7910203da086c1150656029c08680f5079e0f2c1df83b9061a08f45ce870d0e06186c32c856486c717f41b18019206203d45be4363822a00642fe9031065603d4882906b021a04542fe832b014e03d4008806920920764178851d05ea0d8c0f884950dd62c14316cabf0eae276a2fec11506560dd407a929307260ee41c7c85925410dd621189010d010d8e2118681014e043407a899713260e3c22c8f84814f045408680f508460064121862d0656029c16682c70c3e25d41c9910515061a044cb885906ea0e3c4bf83630bfa456c039834a86eb00441a38aed0519045632082cd021a190431682ad06ea17f41ae824301ea108c00c897f0c3e0e4408a42ad859a25ea08ac989022a01cc2e289eb055919de0ed900c8ce703d41e483cb07f6117c84b4653805e41fa320c0f51a5118b608682cd1345187e16682c312ed17f6166890a8b7727bc4cd863d15b5159608680f502162f5c6a3455b879e0f242fa806b0bdd15662a08d40871f19cc4d1434b9ae2021466342678846004400f801900460f2c4f589490d35090e16682cf1305084e00c824283eb0f3c1e48bae821b03d4109842306961a040fa8267021a029c3ea83a10d0a0f34852877b071d14de1e783cd2545) (ReplayFast.packedGroup 6 0x11647cc8fc71dde094c75e419b8e0e03ea079c0a7039607540ec81a30156066c54488f112be2a5c383853b01f6034c50280a3063603cc3fc8803115a07cc3b5873d0e6e28b4563838b03b608b485e41f38f2a1f348dd8abe83b702ac544801900e6008c69d879f157e0cdc26284db01d211741d58312833707640e580fd033606be3d28d3a833700640398461076e41aa08ac95908b21e942a68d3b1c1a39dc1db807d1f0103f605580a701fa2a5c3848b6b153903f605381cb03aa068c05580fd0f2a1f0c3e68a19022a185457540fd814e02ac07e89fd14321cdc59340fd9a76076423081cb03aa068c05380ab08b21edc07e8803022a1cdc59388e912b2034c18d8b08822b2a744b989030e0e03ec069831b0b8103f60e581d9034602ac053842110fe03f42b38a9d15d625cc2628ab30a9635b207ec737072e451c5938547152a161437e85110ed503ee1e483cd0a76129206ac1b526a102ae0cd8477014e10841e78011079a008c06a80fd022a1bf427286e909c2132c39e81af019602ac0db8069024603ec0528ae9192103ee12480250022006401180fb1256245c27d88c90c860c6452e849e836f029c3e781d90a721e6c2d7816e835f1f3c2118f4324422e8c0d78e890f3502ae053819b01aa2d4c07e861d022a13943d684e101560b3412888192106132c23b80110046032c46c89f914020c9422b80f5055e346c92781b70f36245a055c2cd04a2204c86683190df6099c17488e5015611ec22b88c90a7235aa08ac0fd0c3a066c16680a701aa1f3c08a81f304ae284418c824f04ce23ec0ed919a84cf221c41482c504a1093e1e783cb061a0df41c98b9d072a0e5c4f2861b12d608bc1588071103a093a12bc1f3014e035423b83cf00320f2c3848b6b048e0c341c98145173a0e544f2861b12d60ac485642479e861f3c008802322b2409c0ed80c683e7029c0cd80d5059a1f3c07e861d022a34ec23b83270de21e7c0f982470e123d0c910832b16d612848da8b49045a0e4c8ac9111204d091e3e78a19072e451c802916b0a8e091a0f9c0a701aa1f3c69d879f03360b3407e861d022a092421183cf079607cc382867d0cb2095c13886830f36099c7fd83711281099e008827120520b6c03342578c3a1f3c1248257072e1d448a3916b254a151c3788825094246d445089d706061d3212bcd3b138a209425088a304ae2d220f9c7cf1a761e7c08a8b6b104a12840f988a31692271412bd0cd07260b4c4438677120507ce5b5879f079e0f341ac8a3f02bb1cf437441158f9e34ec1e783c903e2488408a815d0e0a17dc5b5867f04ae07cc5a5411583e20f3c1e48a1103f207cc56789bd0e0a4c9207ec19b014e03543e78d3b04921e6410f80fd03e2488408a870502ba28440fc8ace82bb07c491087cf1a760c9c3cf815d072e451c802916b0a8e091c0fc896322c22a92123c94b22c228020aec15d04ad04560f883cf07922dac2fa825703f20bec56b40fd814e066c12482cd01aa1f3c3cc821f1a7603f408a421f879e0f342dd8495032e1c148574115814e1f3c5a9825d0f3234ec690867d16d62bac133819716c61a3c7c684471c46029c5b582670f9e2d4c00c8ed7242e3f9c0a282f716b6409c5af40fd859a092431e86f11a4219f45b5819725c22d8a06ac19b059a029c06a80fd0c7a0c9c378821f048e0454586410b821629d208ac0a703360b341e480d501fa087c13b8197048e1bc41e781f12442462c1668115159607e45064277833603f437880a7059a0f2406a821f048e26ac45488970c7a0f3c13b84590daa19c414981f1255a0354053819b01fa18f4166821f048e1bc413b845904920c9c768868b079e0f2c32c861b045a222a149c2cd0c7a1bc423a4277833603f437880a7059a0f2406a821f048e26ac4548897058a22843d783270c7a09241e78ac704ee0a4c15682b9157608c4347824f0b9e1b3a15cc3cf079a0f2c5888ff90dd215044ed872f07190ab6211868b0d361b4c322854085270f3c1e683cb0cb21ba4397873d105628b44ed838b0fae3fe213bc19b01fa1bc405382cd08c2035410f82471356228c86688a9058a0c9c1248477079e0f2c3828709156e196450281f9110e0ba415f88f113fe276c49783931ff2075417f8ac0848f1e7c3db8ac6843f1bc431e82490f861d445b58d3b0e0a1c2433e87b7156e28140fc8d21254a18b207ec0d503360b34230824908ee029c00c8abf08b203f43e183970ea2451c5b587050e1219f424a8acf142207e46908f3b254a22cc4f28e4700e225ac4db923481fb035455f845903360b342308249014e0f3c1e68aeb0f4a34ec10f81970c3a03f411c901d0cbd065e1e783cb04ce184a07ec3fb03360b341e4846101aa2afc57587a51a76029c1248459043e232c23b83cf00220f34011861d0c8a2b3c11c86e90ec21c2433e8a1103f23cec7a48f471e820edc1d68ed70cea11ec77d8ddb137a3a8c0da8b5b0196441c4b580fd032d08e61e783cb0e5e1cf41c68a3713ca0e2c9a6421f95d60f240538423079e1a6c2dd8adb0d1e3e1c7eb8f9f1196197432c8fdb07f61c1476b85f7088e384a06ac19b059a118405387cd0dfa1e6469d8b6b0c3a087c11c87a508b22b8c11882471502133c2738ab31206070c06a424788461a6c0cd82cd002203d46b982b10d4e27b46b882d321e2)) (q (ReplayFast.packedGroup 6 0x4401180cd037204fc0c08a7a837324e4499892b064618bc5268301034d06de0538051056a11845b587090e0a1bac0d68d3b003e08d439b85f30f7e293c52d8a4714a627d422c862f063a2c9476888a111561a2c833887b035e151c7878586835f0f341e5879322820c3c4a884bf1002292a0d6c01f014e04245dd80aa80a3029c08a80511a75066605387050dfa1c245048a11059e29320b2c6f113f904861c2837f147d03ee06180fa80cf0e1445088ad0f5e1f9c3bc83a90592019a08ac01f022a02ae59980ab149d04563ca801f014e1bf484981098d962ed452740f58d161a3c06acff914ad034e1888a28814b151c18880a481571edc52d40a59496152453140678212269a00fc0110032019c03480d3003e0514313801f0022019c03480d3014a00640a28b40814b034c05383bf0f9e014200fc0d30022019c03480ab014e1084011801f0f9e0efc1dd81d305ee0cac07a811f01aa41ac49385a514f5007e06980a7003e0efc028c8cb08c24a8200fc0d30022019c03480ab014e006400f8a89124e14fc0908a9d02ca0eec42c845900a2073c24c8073022901460088023018e3d0c0528051029e36aa0b2c3b5066e34ec3d08a948243019c00f853f0156249c06980a700321f0c8a383bb13c244940c080f508c2224a00fc01f014e034c03380f50776232c069838f077503d600880231535007e1e483cd014e1c1c2528461014e034c21183cf003e296495040f38eb61ba206ac707079200441e680230cee14d406284a481a7029c06987cf08c20edc008806700d207cc05380d30f9e019c05580d5125e2a244da8707079e0f341af86e90e7a28b206ac0a701a61f3c23083ad076e0044033806901aa243c22c80f51b8e09fc07940f58156019c49380d3014e1f3c3e184210046070c0da88c9120e131c2b1913b02b103ce4658f1c81ab108401181bd1b8e11644fd8a392499034e0698d3b024203543d280f481ab048406980a701aa1c1c69d806708420f3c1e6802309b61ba439e81230f4a0044230806700d224bc2a080f28243034c23080a701aa1c1c5b5801100ce01a421083cf079a008c563894108b21ba439e812301e7328409b8cf281ab034c69d80ab014e2a243d287b7153a2eec54a40d380ce02ac05380d501a62a744938397171e091c4fe8f7b06b62892069c0d516a6019c053842307920f3429a8707094a2dac5c684d52442034c54040d59a761e7c05380f301aa1db2079c01100ce01a405580a7084214d454a8927066e1eb427085a114ce04842e140d5814e108c1e7801f14b2004403380690156029c210802301aa2a5449384e5170a031c0918a7a81ab2d4c03380a708460f241e684d70e0e129426a8b8d14f24884744825c81a70974744876c80cf029c21080110046034c07980670a721e6c0db85af01aa05ac8ac919b0196176c39e84d52496117c2d880fd8322080a033c0f31a76019c06980a701562a24383853b16d61db456385af01aa0ef419b80f58f3e2afa079c0f300ce029c05587950f861f3c3e683ad158e2a2455f8a97140a46ec45087af01ea268451640f58e6a0d644158637136903ce03380d3014e02ac3a583c9077e1e543e187cf0f9a11845638a89157e2a5c38380fb017a281405188f123761bcc45088ab03721ebc84180f1035a257c8c2915b145a0ccc39a838b06b2264c3bb81f903ee1a3446582cd1a9203d44478d3c81ab108c21083cf003e0e441ca8a592495019e03380d50331019e06a80f301a6029c21080fd0a7606bc3e6883703b2492c1ca8067076615b40b24067814e034c07e80f30a7606bc124875908420764925839503b6009441b8a9701aa00441dc83330442019c46981c30cf1092605380fd0a7606bc46585f283b3029c06980f3035e20dc00c873d1456066e039820281fb02ac06a88e9038615b4069846108b23c0a06ac56d01a6029c055914f017a27f40cd8a9d01aa1e543e68461152a11648dd81d911421ebc07e40d5953a15b421089b70ace03544ac419b8f86255a05ec0bd0335076e06980f30ada11840ed81f3077d076e06980f30ada11840ed81f396b6080a0edc0a701e6232c1464199803203cc2b680d3014e118412487c30ea22e7c1df40f38ada034c05380112052076c0518163220e03cc54b90470e0e11841278f7b033207cc1244199814e09443d28d3b01a6004481481db220e006419982d7150e29fc8ad8145173a232c0cc4251814e034c0ed816301e61c1c127856d08c2411c124424f8f86424a124c4ab120507ce2b680a70f4a118469d87cd0f4a116412488bb112a093c0f988ab210609444bf810921fd094622c87a5079e0f2c166863d0da61a2c347869304a2070c38c42519e1203c416988d4849f0bcc47d4249914a1ff40f988fb038603c20f9d1bb06de25ea079c011205215b406980a7015603cc0d787950f9a118454a845903b20e5407e8a871176262c452836e83b31dcc2b6842103b1076e2b680d30156029c2108f43033627f40798773035e1e543e68461152a11648dd88a10f5e03f40ecc9590ace06d42a68f1881fb461451290ff0a8e15241888a8481e7034c05380ab153a1f0c69d85af0f6e2cb454a40d3814e02ac00881d903aa072c079904912d2054c0cd8a8911d203f47a189fd063625640698a8908420f243b985670a9a06bc3ca885908aa) (q (ReplayFast.packedGroup 6 0x45469d80a5046a1dbc3978b6b163e04848a7801f051e305c19080671c96034c16480bd166202ac51b40d3822a34ec0538045002201448148c17133e1c940e840bd86420f341e582c907522cc441d883901461ff43d7889d0a3a0abc87f830b08662aaa052c115014e01143848b6b00220144034914f003e0a3c8148c1701f6293c06988e1148e260c5318a1d064a029445d88a50ffa392c0788a5b0157028c28e4045814e007c05e80f714c6042402280ab119634ea022c0d50a8e007c05e80a700220144814806901ee298c0848a5b0e6e2a7c4fa8a4f0eda2bf43ca8a472376118445088a9115611644429067112e21ec2c38583051e06d428b851312a215845258467200e12a4022819909d2294c52d862f0daa254446283c900320fec07c84490c0621341f585fb0f3a273449183ec8333007c1218923071103e636980df856a4a8206ac01f017a029c008805100d203dc531810914b61cdc4fa83cd079606643b68afd0f2a291c06a91bb01be12fc45584d101a2420c14780f911c1035600f80bd0022014481480a700d203dc5318737153e294c0848a5b03321db43178a4f08b22bf4523879513ea292c06a88a1115222ac8338897210606bc400868b12a21b4c121838912460a3c58088e08333007c05e80a701ee298c08480ab046a34ea084c7370dfa3ae207bc01f017a1dcc0848d3b0fb6118400f872501ed0356053876d0f2a007c3b786fd2376296a052c73507161dcc14b8779014a2542069c01f149e029c008805100d2006439e91851c5a01cc4a889cd036a01c46598153069902f605e8a0501a60d4451640d3835a34ec11a80a7003e1cf406a89a4817b1ef40e380a7002201440348d3b046a02f439b876f01a60c5c06a8351014e0044028902900d234ec11a87370ede1bac54f8afd0f7e071c1678a37144a28c422c8e4b0c5e29344558ed1070221ec34589c90b0e151c60640d5803e0e7496240d3814e06641c1837f129646144f840bd80a2029c05e80d50dba1cbc39e8121036e2b740cd81d911421ebc069835114321de414b85470a92252c1888a0081a728fc3bc85470a9a1524069894c836f073c05380bd01aa1cf4090872f038e007c21181db036e0ad41218377046e1a6c10941b7862e04840e383cf07960ea41a88839147e1ebc0db877683b723640e182cf241d073e05380bd01aa1cf4090872f038e073c46c89c703860c843dd82c0839f0c5c1a881cf0f7628fc41589c883b31c5c8dd871b0dde18742ad8a08839f0b044e383511391035669d823501a906e611b82128337284407ec351146d02f669d823501fa029c008805100d202f469d81c7003e0f3c1e5872f0e7a04843ed819b062e0d441678a3f075220e43d7882b0eee27240dbc68b0d1e3fe4519419b838e27f450c82cf037a22ec46088610fce0ea417e8d4f09a6280207ecd3b01ab007c4d24051803e029c21081ad1a7608d407e89a50e7a03540288a4f145a0d445028355033624ba028c45900a1066e925914f03c501460118421014e014423081ad1a76007c11a80fd134a1cf406a8125003201cc3ed87250336286c9258907036e06cc48f41b787920f2c7868f131b9e15ac1f0419b803e07840f1810316b103560538051056a06b469d801f046a0f3c07e89a50e7a1cbc3ed86fd0796066c0db8a63143a11641c581b90c3a0e349a2934f139a1a2c06a41b994c60f3c1e481970bde295c3ff8a52836f014407e82b5079206b469d801f046a029c1e789a50e5e1cf40cd87db0dfa04840db8a3f08b21c940cb85ef14661ffc51841b786aa0d441a9805101fa0ad423081ad1a76007c11a80a7134a1cbc39e819b038e04843ed81b7122e06e446c8321075220e43d781c3943206f61e783cb10561ddc4e3868b0d1e3fe450641b980320cf406d81c9158a080a0dbc05101fa0ad40d68d3b003e08d405389a50e7a066c0e381210fb60cc490181f1036e453c4878c1703ea242c16f89330ad218cc1168a26836f01441e48461035a34ec00f80fd0fb6029c28e8235134a1cf40cd8459004a004400c8023079606e40db80c30e4a136c4cc84fa8373029c00f87db0dfa0f3c1e484cf0e4a065c2f782250a5106de1e483cb09d61c9420c419b814e0ad40d68d3b003e1f6c5278a2d0242066c1a88a050a3a028c1aa892f229e2cc4478419b803e293c053828f037624bc8a78351140903f602881ad1a76007c05380190f7e2dac3828709036e03f455f8a05156e0c8c59288a1115a22143f38351145a38b481882df13b60b043ce81a3051e2aec19c836081fb06dc0538051056a2dac38281ad1a7608d439b85f30f7e071c0cd80fd152a2a34526838106fe27547168a24833706dc0e381b908c2007c0cd81e3020626245ac419b8032066a0dcc1b7014e014415a8b6b0e121c140d68d3b003e08d439b85f30f7e10840088023019a078408f813f200233a449c893312360d0452640fd836e071c0538051056a11845b587090e0a1bac0d68d3b046a1cdc2f987bf0022006401183a301fa1e4c34588b3037203340de813f048224e4499891705ca116478841bd8032029c39b83a30f2622cc00f84210046224489d81a083730c4410181c909d903f60db80a700a20ad42308b6b0e121c140d68d3b046a1cdc2f987bf0ac206e40de80fd02d506f600880230392060452041b98a8e) (ReplayFast.packedGroup 6 0xf341e5870516d62cec26b84e50c721ba434d873d00221e9c50c8351147d004600880230196298c4fa8a4711c2295c054868f19c9019e012804508ca029a028c0a70e122dac0128b531a76011400f83cb1676135c26587ad09c201443d38bc515662a0431c845715c60f9c6af4051808a009426b8b53003e0f2c5238a4b1486115c1e98d5f14a60f9c31c8a56804b029c02287cb004a028c38480f101e6014403383230f2a0f3c1e680ab070a02941d481bb0382035406986f10e2a22843d7868f0eee1cbc37440f18bf60f3c1e4861d13de0a5410a85f4814b20ec4528051014a019a055c0a300a2019c1918045014e1f043ca82cf01e202ac45687e7075206ec0e08941229e240a055c067004a189405540f1814e014402287c10702048471689ec8147019c0128051008a029c3e087950146286431282cf06a228fc078838312e646141b3894081e343e445687e706a228fc19183a906ce06cc4a0918512e5028e05380450146007c12182b508461f0401285fb0d3606e41c440a380a20e1403380250f2a028c078859900ce01441c28323004a1e5434786250eee43e436c88a1115a0d9c44287e70bfe0ea41188233038206cc07a88c91216241c491891281eb01440338795004a189402280a701ee03d427188dc81ef4614716894681e301440338323004a011405387c10f2a27c431280f103861b5c38a88ad0fce0ea40dd81b3122e46144a540f1864622ec46088a50fce1c541d486f1038227f426c88d8814701441c28067004a01143ca873506a206f419188bb118222943f383510752070431288d90e2a13640b2406780a2011405387cb00ce284407e8051008a029c3e5806714220c5c3e08aeb070a009434782cf0bf61e541e783cd0e7a38b44f282330dd21c1414a8acf14461e7444687e710460ea4041829880cf011405387c10f962bac012868f00a20b3c3ca83cf079a1c24033815d146d019e1c287350eee23043f380f1063e267c60b8353137900960288045014e1f043e58795079e0f2c0128aeb15b60b3c1c281970c3a028c397873d047228dc22b835114f22844326899f063e019c078c3a906aa070449c914f11f5028e02280a70f9600941e783cd0146284405ec7090dd1028e02280a70f96009402883cf079a0d4451b86e91c5a009402280a70f961c145678051059e2b6c3e08aeb003e108c34f89e509021a4c33e82df133e07e479f406790721ebc90c877726962792012c051008a029c3e0879500ce02f405180f101e603dc0128a1912f60e1407c8a090576293445081bb03661ebc48b894b0386461439a89f081f3014402280a70f8228641c288c30f2a0f3c1e483cd07961c14322845f13f2115c46586e91abe35446b885ad0b3e164c39784371a0e35ac6b6916f2689009607b80f300a20c8c0538795079e0f241e686f306a2009438288cb0dd217dc39e81f1161a25fa012c79521f2228c86680f701e203cc0288045014e1f2c00f83c9004a0044113865f07f603e481482e103f6439479c8dd906ca0d9c0d5890f0a723cf207cc0f300a21e541a886f30646029c07c8e2d12fe28c40fc8b0c81f300940088227014e007c16f825481ef03c40798045014e1f0421184810c9a191c345869f00a20c8c3ca80a71c5a03d450489f90dde093207ac3230de60d447688457144103ce167805081e301441678045014e1f040288709079e0f34374873d02420c8c3ca80ab114222b43d787e707521c241e783cd0dd21cf4090872f079606ec0e081b301e2453c481882b0eee4d2c46a40f18e5e2504464890710560cbc06d9013122503560eb84d91191034e00f80a7047a453c08640ab80a2029619180a48147019c0288323008a029c3e0879515c60b3c1c280a3141a02ac15b83a8817b019c0288323008a029c3e08795032e2b8c16783850146283405288ad0fce0ea4055c1bb038224d48a788f6814b1e5438d40a3864643e4456836706a21f9c49a8a33075246140d9896680cf011405387c10c3a18ec0cb810a80a3011405387cb003e296c028861d0c4a18f45ba4051803e1e5405380450f82298c3e58a5b079e0f3403386e90e7a287402888bb114a1d6c2108011004643e44fa82a7148e075c034891f024616b450d4067803e011405387c114c61f2c52d87950e0a1c2452989f5164a228444287af00a228740338a570f3a38b44e640678f2a007c02280a70f96296c38489f50e0a294c59288a3219a1c1c52387c111960f240cb80670cfa260c96181f9110e138c4704067814e01143e0801f0f2a298c3e58a5b0e1227d43828a53164a22843d78051143a108c2408e2d0d3d014639a838b079e0f2c415877701ea2732022c1ad008a029c1e783cd1a761d840794045803e029c008805100d240a40228709229e03ec60b8b6b051e045469d80a5046a2c7c090806712062a744d3832105920ea4598883b0146229428e8e4b15d5019e0528045014e1c245b5801100a240a403481151a7608d458f812103ea453c00f828f182e019c4788993145a2adc16480bd14d62172033c0a7002201448148069008a1c2408a8d3b014a08d43b7872f16d62c7c09081f5229e007c1478c1701f6034c19080ab00ce2894546898b161602f2069c8dd11a20b2418f83a910721ebc14b90ff119a151c2a4831111d902ae053801100a240a403480450e12))))) (q (q (q (ReplayFast.packedGroup 6 0x34bc11accff010632da079c27901e501de03b8d2e83ff0a841d582dc80ef07fc03b823501f603d211ccaa722ba3aa411c8eb7201508d696681ff80ee01ac64c41b588f600cc380413d84e6334c6958d3505ce092c21681fe80ef34bc09e80771a521b2469a413d827a2a9c03b83e52646446444c81b50c2e05f404881c6827b34bc09e822f859a32da09ecd2f027a41240d6413d80ee0f9409e8419045e01641429133202245248fd87050ed617d41db91210dce0b7470a829d04d645f4185833b046212fc27742318cca3b0c0d3422f9a5e01dc1f2813d1332326403f92f7196a32bc90b8cbb029203ca0d6d2cd193104f669792cd1dd63262088d1fb051e1e3c29040f38b9210e4329407781e601ac2f0811100ee03f2088c0f300d6044491b822e81eb022c69440f381ea03cc07b8111822232da079d01701ea04443458fb1027a03cc84590492266054c65f8e4f046a32c465d8253195d04f607a8fb10222187490b8c8e81eb03d48c340fd827a4a2207ac0f5209208ba07ac1110cca08c411f917302a606b40348dc1001a00a407a8cbf2346393c65782891cba03f472f42898fc6330c07ec14d01f908fe332906b046205f4144915d00e6005411f89a10d0908fe092850d0a160a2423f868922724472118c111196e08bc69780d5082a334c1188d1d19d642041298d16846300c406a823f038e13d41678cf119ea0ff40a6847b1de61c04422856f204208c467b42cf9a6234ac1fe8252845f34bc694808b193104463328d2f010633fc16782d300b2412414290f101e6422c8999011229200a411f812702a616fc2ee874b045e34ac1fe83d705ae33dc66f81111aed0b5e4229021108220140858cf51cd63372169cd2f00fe3262167cd2f059b021469440f58a0638a2054c0f5015106d602d82a326462a9c8ae9113219e087c0da42cb827636fa164c57f0d3d065e44f8196858f071c280821f0bb217a449242c5858a21f2053c17d014d0b160d984a2858711e423e86da83eb08940fa42c1a3f60aea15fc50f03de11cc01342bd93b23b9215dc0910a1e1b842fa42b98136026428742b78e6e1f043b542b180ba026401342af8f82451a156c69d12f20aa2153c28f14910a9634080d38366034c3b5427d80ba43bc0d341bd80b606cc83e89d90ed61b7c37e82a7110604bc34e869b054a09f48a3904b037a13b2153c22718a22f8a14ccb1d0c5e2c8214bc1ef052b009c149c47301410a3e18690cf12f1053e0a78cdc827301d409c87e4851b350c3648d7884ef1d6c86942678c32479212ec785142d095e553889908824cc212ac4f9253509460068e6c849f16b433440ff81fe061425a424d8b360eb43c14249876e16b496342478bbe169c2458f14848b129c2a8424382a639c2120c4f7198508fe217842d1aa508f611283b7090508e62d68aa722ba44b48e442359afa3ec4660423384a633ba118c0590cca071c27a82250a0a11fc74f8680845f08940fb876b0c0a440a116c09913124b2a112c5070cda069a0cbc0f5032d087e3328f14843312fc275421380b206ba103c76515a107ee3aa803b21c20f7c23b85bf12a61ad20fcccc7086236320fbc1b303e903de14280f683eb40540d3407780ee080a0f9c1b30a1d0046008820683c3004410c41db80223fba0ecc0111135075e008852c83a3004471a40d9802203620e7c0111e59071e0088af88387004485541bd8022155a0ddc011264d06e600885d0836f004486b41b5802247720d9c0110e7106be0089144835b004480741ab80223ff20d3c0110855067e0088fea804f0044013419b9e563ca207dc2a301f5066689c913a832f004457c8427051244e20b2c75504f611644b8415d85f2480c42b849309e504863fb80b0822b11ec291410d8e8e0d32085c4f70ade149a07ec4f70ade18fa07dc2830c4503e627b856f0e010356008866515f2016499380d5084e18143408f15189e0a7a07bc577116503d6991860501a903ce142912681e3437450740a98152436a06bc2810546188a06ac0110cca016c4908fa68157004401d933f00b20a8c055842a81a71b8428740ab8076174c3a0869e8153199499582a30506098434f82d90e6e1f0c83e40a782a22582052c23b0c8e433a051c70f0ff501c6008823f048a009a033c011149217b43c74051a322433c5eb404580fe3962012c0cd09ba0312011c2370d39007e18589f2803320cc68740118032004430e80251a76007c05383cf07962cec5b5821f0e0a04bc14a4019802218740128b53008a029c37e84e10b9a117c5b5825d033e065c3148a7480232d4c022801f00220064529802309ae291c1e988be8047007c028801913ea0044529802516a634ec02280a708462cec52d8737200a0c740338951148e0f4c52184c91496035c0d38547104a1e2c3c788a106fa0e845b88979217a2734326822f130500660088051004a2d4c69d8045014e1ee416780230e6e40145b580670dfa2a545088acf12d60f4c18b838314f2132455580d7003201c456d80a313ca38b407e40a384661a4440f4071879e0f2c1e04019804a34ec3dc80a7008a01440088023200a0b3c5b586fd12d62b3c508801900e6007c1e783cb0cfa267c0fc8d210cb23fec4f282df00e2390a011c0251a761e9c5a98045003e2cec26b8372802301440128d3b008a007c0538423079e) (ReplayFast.packedGroup 6 0x12dc0e684ec83ab0194066828303fe019402680d102da00f4066828303de07b41d881cb03aa42cc7498edf127507b60328283009a03440b681ef007a0a6406691ef05c209640cc88af2402032c0ce87590256092a0cec48923c903667498ede81a3033403280d901a20a841d5822d2226262410240d181b2019414c85e923de0a0c0ce804d00ca0d1c06880d914f60a642f480cd0cce08141db82f925fa40dc25e8185222607b488d420580ca0a0c1b540d181b2019414c85e923de0a0c068819d842a1fec59e40d980ca00f414c80cd05a6082c1418215038607bc17590b3004e47bc06c83b7033a092a06cc065053203341698283042a0b82068c065019a0a0c0ff804d019a0a641698a7b00ca068c14190a703e20d1c139836b05f2081410b92fd206e03448899147209a480437280d91c2a24b43998b290a9e2bca17cc28305b20bb601c88ef0366007411042d9925a2ce449b8b2a84e7019406691ef076e0b6413992fc85b30a0c59e42d380ca0a0c0ff82a5807a07bc06280250efe22ba14ccf9100c90a5e25e818522350a3638487fb113a097c59e4273876e16b4448424b9ad232b2122c2a122261e047a24233853218f43198b9283df00f400a8021012e4bf411082eb06263b7c56c40e9807a24c418990b3096e42e407441319d8e36d40a68e1a80c304c41168060813f07bc5f8836d18420d64617406380ba026401e8931027a42e4062404d80ca03340268063045a027a118cc5507de20f43d58c56845b0a0c18381c3113a06ae10a8688813f08bc030c2830d1244e47a1806105c1018e06680650cce027409885e91f7e027c03280cd0262027402e80630333097c85981aa80c70194066809d00c60a0c0bfc2e105b60ec40e581d5053a42cc74983128263027414186892272088c030809f854205fc864911280c34bf44d08060813b0a0c0068021013a027c110822923ca097c97e8edf0261018e06680650cca0a0c33381990bd23efc03191e9024626241a289eb06264bf48f0404d80ca0a0c333809902a201340cc82a102fe17a41169112845f0a0c2f482150ff60b820ccc1990d11070e15081c283df0e949558bf0819b47bc101404d813200f4141813d019a031401284c707ea005c02692fd0441070e889839705b1066e8fc90b307e904f604c805d05de0bac7df90f3227642cc0db868881eb48bc0cd40bf8b920452032cd2f05a603d402c8065037642d427f813d017e06e410f413d9a2a03d409e8064832700ec875413d8236016485a8d351a52064c09e84031a5504f60b1813c832713fc28080590325065626183f8832700ec8768dc10a660f8a087c09502662014087411b80b242d40dd8665050a45249168a590c1e4cd2082c747069101960328d14817f1994304933480cb0b4c118822f01ea016485a80650a0a08940e18231009606541818aa7107e157c8d591a50dd229541fd82691a62046c24d819306261c8c176810509da0cfc74e80c880cb0194118822e80cb03d402c80bf00ca00ec14b81ee80cb03d405f8305155208c403287f102364a7c18c411b827a34f41198cd480cb02fc55480f500b242d41608665054a02fc55480f500b242d4160804b04e644e40328311009603d402c90b5017e2aa416091230366143c237827308d60c143af82f922720194118826900ee0b3492a80dd003e046c5788b1306420c6a08dc2311a621b240a38300817f2aa441f823101ea016485a9173220e045c6e080bf0fe249541258d3d19aa35146808319159902fe07a8059216a20fc08b9173155209a408d8077017e40cc1df85b117822c6c1aa8bcc817f016485a883f022e01b46e0910722e6142c5548665048a1a0470a8315017e0a3218acaa7107e2a4c3948315022e2aa4025814522aa050c30786991f7e1f543868991051a115c18b84c90636051c68086c91a190c6e58b8af1161e127c58c41438096050a14bc04b00b242d48248727154e0c2c14b42bb828e0534667414382864cb2122c059216a0914332867f0ebe0aea18ccd3d0806351a18bcbcf162a2f6428f828c860303d402c90b500960c0c160866506021a0489c806501a63c04188d00b0e4d0c1602c9049006e07be0258aa7107e0b340f781d08607182414f83f90e821572180c04b00b242d433282c104e60a9217fc14d03690aee7df860f20e216f2122c117107d08c607a8059216a199415a82850d06491438281b30ed608c484590292076002415d90290052002481d812700b219941188683216a4914382874b09ea1a2c7df81530b6a09144b680831a1109161fb83fb0cca0bf417f886510ce3554428844304890bfe217852705fb15f493e42bb8a1e0aec2378918821710bc08542fb92f20b7a17bcfbf21690bce8a39112858b0b1434040f581ea34ba174c6190dd103d664c807f196e326416991ef01e90b960458d46848b0a7c12283f885bf43d402690b31fe21cac99442d7811634fa169c0771a590b3e8308c9e859b1ea40394115886a045215fc5b907f104860a3803505ce3a6c23d8120851301dc02242738cca46b416086810eb20afc287846f04dd045657b886d022908fe7e48fd920463f3207bc47b168502363648788810b433c3504045808a26fc7be4045808a366c0428dec808b022c02240779a5e01dc67f808d1a5201dc67f8089047e03dc64c423f80ee)) (q (ReplayFast.packedGroup 6 0x5c34f846b08de17140ac84ec813b019400f8021002217a401287fb0cca0134011808d248a018c0918a7b05b10236006926a804b0134010906d00ca199400885e90cce009417a808d03b607dc05e80d3201603f2046c0210022009495f851d009a41ac07e915503ca16b40618119028500960268665004a018e83580fd009601cc0be8184804b007c1b5400f85d619945cd83b9001e1c9c85985e92292151406880b68043019401082eb009a042407e4021803e0134032803d0cca018c01182210042005c96b80251ba6465a011c8830666008a031c0650022007c0318665030a0daa031c5e90cce3efc8798062803f199403280110bd2013433382090436087433f80bd030a023453d906d216a027400f80e9004d007e332847301c602848f2826f06160c3c00f87410e4e031a046c0650cce00442f48665009a036c0648b7720da42d40fa808d0592012c1c982a8811b036c03280110bd203242c4804d16ee19fc3338665017a03f485a81f5059215fc1c985c503a6030c5f4808d12c9032602680e9009a00440328211043603f4332810303ca077406484d501b2066a06dc04d01fa0c4483540bd80ba0bda008c0db009a02f444181a5207e0b4403280110cca008c196906b01fa012c03989a102fa05b40c1836a81b7013405e8883034a40fc008866500460cb483580fd009601cc0be816d14f6061404e40bd809a018405e804d01fa199406d810702e502f602680fd017a067c05e804d01fa04c43cc811d20d504c605e804d00220694332806101fa03640e983bb066e04c40e2819914f505ce06c8313032a134413740bd809a00440d280fd017a05b497780610cca03640c0817d228e03464f581730d3d02f602680fd0cca07940ee80d901a240144f5869f0fc201340d280fd00ca16543338e2d055242d405e80d281a3013400881a501fa0794068851d026208c483591550d32050a068c66500ca013407e81dd01b2079486280d1033613843b1419b81a218441fa819b09960cfa0d2c04d20d60044026823901f9067e0e58060833305f483541958efe066a0c4c7d90fba1e044f3418380b6060c0cf411d80b606cc33291ad00ca199c0c489a1017a047494c80d2823b1d7c37485ad08de11ac27640bd82fa48fc08e850b0e7602f4128418981b249a20c2c98924260d1a0c1c293038d04c609882331b15046634c823082131c9c83540e9809641aa068c3f909920fda062d0331a5d030e6a681a51ed1023604681991ea502ee05c85c7187902e605c836906ba30b205ccc1b06ae307a008c665009a004406c80e8816f02dc4f585c50d3d02de2a282b703c5025e025819526590046026801100c320fc835401180ca0134062866500c20bbc17580c3017600440b581cd0a2a025c13784ed05520d3c889877b0212448c4214097a3f248ac2b089ea8023019417590b3018602dc177803d00ba045c498801115261a2415488430e6e444a030c0610206013403280970172131413781188173018402680b9031241aa063c2a90d3d02e60628097017201940268061039607340a886650cce034416880230342455c46d804b033e1a2406387db030631346ba41838fb6060a063c699018e11a41fc40d180ca00f4113833f03d62474835409780ca013406880c500c2054401e866501963a0c54780970136008c13883090676061415481a1246a444a0c2c1cb039a46f40c2918d09d90616332804d00ca199c34d813d03063d4c0c281998d8e35d20c2ce0f047e3e6a0c1c08d02ff0b94653413d8fba1dec7a5411991ea431423640c58cca031406c804d01d349a483540d18cca199c77282c50d02123c06387e10d3d031602680c500ca0bac030906b0cca019406880970626437c308869c81a3016c01e8931123a03a2011c2d1004609b2062c0d1060e0c34032804d018903661d1839f0d3d031601e826d218a089c01092d7018a00946e940d180ca013401e80d1045200840f580c5115e03f2068c06100ca199401e8103232e032400a8021012e089c06881e5098213541fa40d195f60ed44a78023a006008a063c707215d02760c18b5116aa0d5c5a7406181fa0136032828300c2027402681c3048a06aa04ec06100ca0a0c072822f05060a34344404d80c20194066828303de040c17590b3009a0a6410a809d01b20b6a04ec1cb05c10136032806105d642cc0668103050607bc01e804d0cce04f4063846d013a0a640db819d24021d6439b87671ed1027685182cb1c1501860668065050607fc03280cd0506073c03080d102da017404e819902fd0346032828301ca03440ea89a1040a0dac0d483b72136444a068c28301ca03444d0820506d64bf40d483b7030a0bca068c2830cca4804922811905b2034453d411993120d1c08c89eb033247843b841d5850649140f681d514f5081614189a105da0edc1b541ed8506491416c834703ab027408f4061839e0194066828301ca1a2489c8061044626840b692fd06d60edc0d49113052e451a0e7c065019a0a0c026803d03de0a9414c81030196073c12f92fd033242cc900846d033a3a4c3ac8737039a256c6ba41cf807a088417082db002e0ec40e580d881a30274091404d8cca0194141804d019a0a642f480d102da00f40ea80b70186082c10a88e705d6070c85981cf016a480442187590e6e0d3c4f583131d26) (ReplayFast.packedGroup 6 0x19942ec85e903e900460248077001e0084012879900ca018c20c80110116464420782d504b204bc12e86df0ed5022e33285d90bd207d453b863d0c4a26140528a72809301dc007804500ca0a0c0128077001e008433284190022012404e8b9b05aa4b42024c025001e008402491470116029416a86a08117003c03b8021004a0194008841905061e640618050804b0194035808b0042019401280bb00b607840dd82bc804b022c03b800f004200940dd805b025602da012c0a100ee003c20c8045011a003c0108025011602d40639190816b1bf40f0876a8143022c0328283001e0284151932305c208ec2db825f01e102860078077016e003c03280250506106403b8011013a008448a808b0142165410140a1881e313434c82dc813b088c1a7919081170194035806501162af4032808b1dca429c03b800f0042276439d80a0811701dc0078021016a00940328665013a3e4405d805b03ae022c48a8883228e313205dc02500ca3e4405e409d80ee003c01080b5004a019433280d1017609c4107808b013a01140de81c68177034403b800f004202d4032808b0176245403184191106301c5fc91470f463022068c0650506039400780b50832009403b8021122a0044063c40f025e031636f86e30ed502d601280650cca4ce406280b5004a01dc007802100ca199477280c7019b016c0e381b30a620af2063d339008903160128077001e031420c91911ac9031605a8077001e008433290b70dfa0c2c19e808b025602f40e381b308321dac0eb84ff0a62086205ad12900c9009603b800f0042019433285d90bd617a401281f5016a016c0628915014a018c20c8a7708520042062c66500ca17642f4802503ea016c05a80c4810b23e41cc86a0802f02ec00b402580ca003c03b8025010a018633281c7054e1482012c077001e008403280630bd6106406680c7122a0294012932301a214e403040d18042031c48a867f01a20a8416e40d1801e0294991806500d60342012c5b1004a31246348c6b0c4a1ee47e240d1801e01dc8a38c4d016d0336010867f019a07fc8a340cd801e03263328520818f019403580fb018b008433f8b3c81870a7416d40b58cca01640fa40218cca008434040478b2a445a010c0650bd21764010804700b619940fa408580d60112023c065001e01dc023914880930c341cb83930109011e1438283008900860329149050619940108a610d010086977804700ca003c8a48283050e008403b86650bb217ac2f4821d0832011402d82c7038e14846b287411f7e143c23987c717ae01c40284047a5de01948a48283050e03f400780650bd610648a4821d04120084141828700ee1994290877b23ca030c23980471aca011405a87c500920142061c00f00ee02860e38044808f0194010800f0cca14843bd91e52292087410d820905060a1c03b84ff08d611cc02280b5008e01240c480cb0141026e04d9068817b003c14440bb9ea209d46ef40b79f72382403f8e7281173ee4704808b1a99008633280210d0102860f181e5022e05b204ece051f763ef48118f92811b05fc7d9406387f62ac44cc402180ca01ac03b800f00421994022805b009b0a3c033852080433cd40324011a42e3812007c065001e004455a86650c1225e414f85e112ba199c8a382af0c161f0c952813d04c608ac25d8a128023003c33280650bc2436c3048aa9055a096c84c400f801e00440dd802120d900f648283bf13760eea010c00f002206ec00d80650cce3e4479a85e90eba0ba2008c021001e01943338665011a01940078021002219940318a6f01f90086008800f02360332008c065001e199433380110eca1d7452c89cb007a1ba2008c00f0b4201340328f91002240441438667033e464a008c065009a3e44008830720220a1c084401180ca0134808800f1f22087c0b386650b42027410682d1041e0804844801111ae068401091f303c6451c5249274813b003c0268665013a1d94340409d8b42019433389cb216a002c00e814b044e0bd447188db03c502368368a58809b003c026806380ca17a433389cb20da42d2026c0650bd2199c3328f350eba29644e591e5007b0b8c00d9052804b0134012803d260e3c62017c033005e3242030d0950405013607a8fcb1e4100f62bc85711e2d00962c08f2b0aea3c8a010c88305a209b480182370d45007e85991090625003e032806b001d005e5fc8bed06a22fd2008c05b00960a540e3400f809a005c012800f033e05ba007c04d002e00943328b9b1582007c0088065007a008c030800f044200740104061803e4522012c017009a018c0b6802502260182012c04d00ca0044012906d01d206da012c011009a018c83680650cce19942f4801702da3efc0ed801f0049018e00b8065002217a4026866700c60bac05e810902d5018e0268065002e00442f4866700c602f40b5906b20da012c03981c90041018e00f804d0cca0096031809e8043019401e86650bd2199c0ed81f703660ae40ce80ca803f005c03280110bd2013433380bd02d6067c33280650cce00442f480bd030a005c0b6816b0cfe087410d8209009a41ac836804b237a478c0e3802701760ae43a087d90189005e3328065002217a40268667003e008483680250ff6008c5cd808d013a00e43cc81db03ee0bb405e81b3044224c43e187cf23ca))) (q (q (ReplayFast.packedGroup 6 0x417a018c409265a181c306805b002e41748d588b10bca012c920923d0762099433781b3262e16840ae845a804743ac203817b0b422d1c2eb85e70922450c8764005800a34a2003c147027633a2002cd2b000a001c0118d2d006211442188d391dd602ac0164031807601a477590e700b6144402788991f62072c0e680c9019a34ec3628d348047001c0118ad51f621144005802da5d234da011cd2d000e114401184311a21008e6968007004632641e3802d1a72471c288804100a634dc3a78d32805b32648e38511008200c469c802d1a2900c61418ab11dca294426e84d502da093c0ef81e5206622dc05180c0805b34cc2b7842f23da00b43f58d3b19da408464386af0e96057c69a4023800e3264023803104fe008c01fc17d1b7a36ec05340319a6e001c023817d00620a0c55885eb1dca294426e84d503c6028c42f915f05aa01e2018c0310ade34ca018cd3309ee4bdc0be8d15005a00fc69d803119a60edc2d68ec90d7e02e48f881e2806313dc68a8cd3005a1afc69d874b256d008e3aa86a91b0a339427b856f0d7d001e65b81ad08a2015c00580590a22020c67f80070ada15ec2b78d3b047a34ca003c45100ae002c0d68d2d21ce01dc0418cff209234dc3aa804300aa00ec0348127207609c41e38ced1a2a334c011803105ce025422b886f10ce21ac003880f106a212c3f981e70d760dec1f480ad095a377203bd33b0469015e0d6804f9dd600ae69b80278d5234e2009cced00ae0272002cd2b0026009c695801323de34ac009802b000a101c063402b9a56004c0028d110d522954002802b000a0bf428890e902de04fc02583e522aa05140088407265a46ac0678089098a131c260804f17162bd45b680bb171100ae98a8ca8800b490469c91c1107e05c41d891bd247610bc288844521d229ec0b6802b1a6e198c03b8755000a149a03bc511201640ca002c867000a33b2015c51122aa02448aa8407020e4cb40f284c1019d004e009802b1a7208d405284510016144499d903b050201da015c0130056019405280bf00fe331c35d8cc4817f32ac0528ca9016b1aec653402b88a2002c032401380263bac89e40138d1611448748203016a326403f8cb109f200ac0098cc2805701fc657802b0d52331c217856f017e1abc66240b588a2080c874842f193201fc657802b0d52331c35986af08b2092c66280b5048202fe288803908124c4405f92f708ee4622013c407004d0246025805b23560fe4204916d0d2e02440d340cfa62640bc1ed404f8bce033a008c3490e8a0042009c013009d02d60c080b4809f101c8a692471b95007e82a81be802710248a684b30b2a013c009818b184e007a023c5092446262402340cfa0f209f2013d32d0096016c01d90e721c201a42dc8027107d0336553933126321f72064c1b315fa17e48db40b58b36102428491792302159c25e84b91fe21df42f1865f016a196a009c595229a12cc004801311fa40b205bc135016d0296304829105f501de02c8407105e438403b870b1c06029420390e1105e01646e58225090d021655a8084818f46ac02584b709660b32061c28521e201b401b8168810b182487a82df23320054150808512f21a8421291b8817f098459f851d265502f63aa84350b960f6405e8847083a497a05ec43510e20f62013c0e1004d02ee31a84050a3502de0bc8e3d101a042a05ac6070a85003e00789ce816315bc27b83fd036902a61ff8ef31d2a22e2024cfc303820122052c09113a5028601592c0813b219c0114049812a04a42e582e703fa3f0c1bc81e703d203bc0768343068201243ef409b828202fa046c6d110da3bca045c14d01ed022623784710245008620490eb168e1244010891080ef1b842f84071880e45540bd902f265900b621e802c80cb4b746554063811232ca030c2850035017669786b300a3002c69c4049806a0b9c04a82c3016100b60168279131900960358024808b12c41f94025835a34ba008c105068e01740d3400f8b2639ba005c06500160044007807723b602a4012404180be04e201ec0d5032d00e60a4814e804710ec12a40218a0209da00ec50521b1006e21a8496802f102424e401180ee003c005806523b60042005c00f00ca1994010800b003a005c3e1801b008217ac34d8a5118a2008c94e401b801e002c03b8021002e1f0c33285210f32007400d4017801e199400e807700ca005c99c8025993e0b5c697401780ca01ac332800f001601dc010867f00ca17ac00e8025042a00e451e89a100c6106400b4039801e01dc00e8044804b1994007800b00ca01dc01080390cfe17ac00e875908323594022805b00a21efc290401d80ca01ac0328283001e0084005875f0cca00743e183b3004a1a6c8898c5105aa033a012c00b003a003c01087c3019100760328283003a0a8c16e401d80ee003c008c2cf1abd002e032806b004201940058ee5019a01dc00780650016429c022400b801e01dc010800b0022016c0dd806100ca009407d87990cca006e20c809d1ac9002e008802500ca01240dd800b003a006c7c8803c803706ec00d80210eba01942ec826680a301445eb91e5061207ac04d80708023019403b800f0042004402d80a101160232050c00f00ee0084008806100ca023601280fb0f32199420c808d013b008c8c8401180ee003c00880448117) (ReplayFast.packedGroup 6 0x4a1408681a6806f199402c8037034d00e60408cd4806f14bc010402f83e6069a016c66523fe0444340402b80fa328a014c40d0e5900962129334804718c4005402188c2002a00fc45f001500763528d58803701f400340198a56106c292401780fa3522009c07d1a01003600081010019004621f804e800300047b3400f800234ba006c0011eb9001e0008d40800b0b8400f82dc800709ec23d814d01790006001845101be0002001c0470d6e00066948005001e0004003800d19fe020c65b8ad5088e058c67f84510022002c4598009205209c468a842d1a6e334c83b82e70b96407c80c8ced108e2114001880f106a1fd4024401188a200ea003c00f0002001c006c50315aa056c880800d023e44bc1cd8010800f34a4007800119fe020c00391ef196d001e0418cb715aa20fc45b802b22aa0a6c025883f088e058c142801d00da0b3418580dd01ce0bc48d58ae1175215548d8809f00821d745938539216e13b2000cd31002e001c0078d29000a000400d910708a2002c00c8cff0afa020c65787550802100c1fe80131979006e2288001001622cc44c8025154e33fc00a800907fa051c010819107a20aac6c18a9302ae4c8473884771a4600d487e4001805a08d417e845100021d548838cff1a7211142188cd308f6100435a83fb10ce214469685531a65000622880231a6e0bf415d8cff050a01ac6698d39088a34cc68a84f70242000400d402380de00dc01190f1005100b64c08234805307e46b340278b960452012d1ef1a59008e0259225221e00b2009c0851989001e6988017001e001c6948005018608d400991ef1a6e34b41fe802182ca035c68a4013878a33fc2be8d39002634da00bc00f15a9001e0038d09025a33d2007cd29000a005c0078e3911be008446f850302aa421c228802e801f005c01189690012001400783fb08060ff401286a91a7234d44398d2c804b00e4694400f9a52005c0078023004a058c0b08e71226634cc67680051a6e32dc0bc8d15203e21040878cd2804b25a40049133116600aa011c0171a52001464c80250806040469b8451004500960148451007e4bfc0128026807f0404228803f1a2a34dc021804788a20142021d237101500fe014810101e634dc011c0231a6900a609b8074804744dc0114027a42e03cc96d400f802e00fc3388029001e009a01fc0171a5200a401cd1331a6d00a60218d28802f00a400b8d29000a00fc01c8d31048634dc8248d3309ee34542e587550116334a01ccd311a6e00e48248ced080634d43548d391f6234cc3aa8cb7016e334a01cc0530072011a029cced267a04ec0b28d14808f33340468cf6807f00a401f8153030245fc427403f802e00140148d311a6e00fc35483fd080634e469a8ab51a5900fe8248ced0073094c66940219932040401040299932005c0028d29020234da00bcd29005200e4878800900d60a14228800b002e11440114017876e448416e8237002e4bc4159826b07424ad200bc5ad076e48f48968017239d00e60148d29000a34c4878800900720fec1fe8ea51a5900e68788009224a422c0a9806b20920a14228800b01fe00e402b8cfb04a6339201cc3b722420b749788237062609ac392824c805300146948457005100be02e824a805311440058029008e00bc01c8ca3195632942b784f705fe32440a88103049e1acc6564039a42e114400586af00c900be0238029238200fc0178039194632946488c9f029a02c201ccd31007e00e4228800b00a6361493f80f880a7014c02bc6b31a75014e0be83b70b5a078c0838eb2808f00a4228800b085a28bc0c08509005e011c03292cd19463244779814d08f61acc4228cad0fea0edc2cd81e301d602cc05782e70126325c092828305c20b7411b8399225900a664c8d31259a010c228800b1a7211440118ced08a2002c1298cd30052202a021cc9900fe471c65b40318062084a020c64d05c10076878800d050a01b48aa82130086010498f86890a760072021c69724f500c610384af20f1003e0b088c70b1e1c1c27e8059035e003c0ec402d8096016401b802d031a012c01b815701324c8415885b9012d00b6025883f059a039c15f81d080530edc12485ad0206061c0f1401786120c2c2d687291da900166948d2b000a114400b8d31005200c40059233005900c65568451006200ee69684311a7100c655682348053001400b8d3100522b54228800b008606b2014c01708a206b40148cff252a3442014c005004e34c40148d371a6a2a2c3628d3a8053114469b82470047017469d402180fe331a00bc017000a064c6984017800a005c8f78451040632dc698807f08a2002c20390e921d612440bd910d0b42282c1ee8c91001200a45a38ca51926325c1fa83f7012a12dc4e1918d05ce04cc07588090909005e0028d31002e0084011803100b600ea018c0631931008e011802195aa00840388cc9198a1a946634021806200846648cc70d4e332a027c27f0141005e22880051a6201bc00b820300fe008c654401780de11440028d31040601fc05a910d194a32ac5648c910812179400b8c9721d61244010897d0b422d1c29e8cad02ba244439b85750eea30a2021c8b300122a9c7d884910b420f8c8678ab9084a19b4335853d21c61c1412b87688083012c02d81b909724a3c8d5403ba1d6101c0bd8b470bce)) (q (ReplayFast.packedGroup 6 0x3c223808f1a6234ac68a800319a500160368539013d00060008d37001e20dc3608d3a800300040358d1480030014008800b24a60002008c06300160ad484292a0800b34c40058d37001607c415a8005263a34aa002c00f106e0ad40f8800b001e001467f83a70eaa0f442e5876d077e314c84283c2800b003c6989049001607c415a931d1a5600540088004802b0ad400581f1051601b4814800900e60734230400b83e200540078a45001a058c00785a3031e33b46698133056a33fc1df800b007a00dc1348620801700340b1800f0b46063c69d8cd319da34e400580311a6500560079085002a34e43588d34802b003c00e8d2b001a071c010801f09ea34c42b683fb05fe334c88385910029009e69d86ad1a69009684590f1039a370a00eca07001d001e0038acd0055006641b80c50c2e009200ac417005d00460018010802713dc2b9809a800b00146634011800a32ba006c005196d002e3ba844d0af205d2002c0511a62003c0068029011e111c0028cd100260014006800f0052111c005844f002a050400e84111dd6442c87091c51e9a11dc7a7857302ee1d4c00890f7003100760098005001a003c014800b089e005402a844725f6345c0a084471a3e348c27b857300c1004e002800d001e00a4223808f002a068c28880130b2e442c8428cd11a2e4b6402340138016198c21d8005001a003c0148447011e005402a80131d4e007475083c513ba475a00ec411238a1a9c75540138016198c21d800d001e005400e85730026104481d827103f5004e002800d0052111c005844f00aa004c68b401d800a003401484471a3d0016007800b003a0014208910b238a009c3538f72800b0014007800b005a00cc01a8591237e356421a8d671d1a362201ac02d003a00146c14033805a0074002800f082e47646c1402d803a003c016841723b23554007800d0052476400e808f006500b600586a5005900ce0018eac805b00b400e800f001600cc8ec83fb1aae003c0068029011e002c01a80390d4e3b3201cc015028211ec0218d8a80671a9c7f1402d803a003c0058597243a1a946c0401d802a15cc007800d00160074208903b04e2009c21d866303f5009e0028d36803b00540bb8005001e0034014808f0016113c02a801d09ee338c66b843b0cc6172c1e28035106220b443a884100220f5c9998ce6803b00542b984f7000a003c0058141004e471490e83fb036a00746ab4027805a00540a0857309ee00146c780271ab900b600a814102ee13dc002800b089e004443a88691d36192c6ac402b9aae1ab46ae400799c21ab467340058056003c0068029000e00540d1806f050a111c002803305b60ccc82a802c80674bc41c9802d906e0ef2015d085001d00a602b801480370fec5668d84802f479c178832b05c1005667f8015001a003c82090490b56001c69c83f11a5634b40548cd2802b33fc7b6800e801b003464c401389ee10d41e28663083e1b42008c4f721a9003603d804b19fd002e69c8007801e281c00680072082002c0324007802201040088013000e0034029801118e2005400d807b002e343a00dc0110036004a00ac40b240e182470382df002a00240228979139e4c6c0148721099a195c38680ca80370044029800d00ce19c4019840b1a12342c8e28d1304fe408a006c00d0016012402e800d0072005e008802d00250036008800d0f6a003401c8011007e006c00b85ab00be291403e802b08c6351c1fd867a8037006c008403f8022004e03d8012801b00fc914800d0021019e03d8010807f00e4008804125fe00fc1ff92f2807300e484280658022017c037906b00220034029c87900230044025d229001d00be0358665001601640d382c10d0200bc41b81b0805b002c010859d001620dc551802c807342140054011801e326467f80070102023c6944007800e0124003800b245200e4003800b0096007c41b8aa3082e340c01680108097012c00340398072001c024c053001500e60038065000e0124025800b199e00e441b8aa3210a00b2024c049000e0196005805d8b560082024c00700160124029c59100410126003800b0092017402991cd007d0176024800700160f94025807b00fa007c41b8417005a3402024c007001601240258053803e0fec2058d631a0a2b346b0404b801616740104049800e002c33283e5003e008441b84170b3a00b40248059034e01340128681018a4abc30b830d00cd010e21b804307a900ce97f83fb22e100460408d3c800f34ac69b803300fa00cc0258007002234fc080803f80f63412008c03f19aa42146a391f510921fb4008403f82024baa003c03f000d00ce029800f006601748ea80638d7a34d202ed1d51a8e165c35c8d4c80af0204694405399a6003c019805100a602049148cfe80a735146a1805324523402029d2d515990146929800e8067003c0258c9908c21644929846108be0fec0198cd91ac2358c566804e8067334c929846108be0fec22380590066013e2d58cfe806700cc2258461086e0f1402a90850b524b641eb8841108a212c810912b0bf600940d38661105a34c423d84f702823be46c3404b9546003a023ccfd1a3a349c0a0847b008d012664d80811929011e57b804390da3be2020c07b1a0500fe0068878805b199401f802c805700ac6a1403f818a4abc59b91468077) (q (ReplayFast.packedGroup 3 0x248f78d2d1a6a1a1c0024009800634dc69c800f0d4a34d490e930e8007003c23080031a7242142d48026800f012c67f8d290002021c64c40038006003a002ca071a55000e842800d038e016c3328aa300422a9c41b85910b3a013400c8680800300040078d29000e003402c808f088e000c230908b050a43c40128d310b1a168c0ad8017001200ec00291b100e5000e0018d36800f003c842800b003a023c914846108be4bec67f85a907f6001c699400b803a003c8428d2b001e117c223808f001a000c00580231a46338c6c484610b22013c0098d828017003c672922925f6006c67f4003801e281c0008d2900a2) (ReplayFast.packedGroup 1 0x7001e000464c80031a6e00142098d2b25aa3b5a002c0031a6e003c00680011932)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32899 : (runProg 6 (evenMask 217) (s32899,get4 s32899 0) p32899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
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
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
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
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5977 u4 4) u21 21) u68 68) u85 85)
  have u89 := (R (R (R (R Z5978 u4 4) u21 21) u68 68) u85 85)
  have u59 := (R (R (R (R Z5979 u4 4) u21 21) u68 68) u85 85)
  have u123 := (R (R (R (R Z5980 u4 4) u21 21) u68 68) u85 85)
  have good : Claims4 f s32899 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,Z4440,Z910,Z910⟩,⟨Z1824,Z5466,Z1824,Z1824⟩,⟨(R Z2618 u59 59),Z7000,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u8 Z361 8),Z3775,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1133,Z4588,Z1133,Z1133⟩,⟨(R Z2140 u44 44),Z5838,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7160,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z603,Z4118,Z603,Z603⟩,⟨(R u27 Z1372 27),Z5066,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2310 101),(R (R Z6781 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),(R (R Z7411 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z754,Z4270,Z754,Z754⟩,⟨(R u27 Z1558 27),Z5164,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R (R Z6874 u4 4) u68 68),Z2455,Z2455⟩,⟨Z3246,Z7662,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z4476,Z930,Z930⟩,⟨(R u101 Z1898 101),Z5606,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2649,Z7031,Z2649,Z2649⟩⟩,⟨⟨(R Z455 u89 89),Z3858,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1183,Z4624,Z1183,Z1183⟩,⟨Z2162,(R (R Z6723 u4 4) u68 68),Z2162,Z2162⟩,⟨(R (R Z2857 u103 103) u120 120),Z7205,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z668,Z4150,Z668,Z668⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2350,(R (R Z6802 u4 4) u68 68),Z2350,Z2350⟩,⟨(R u108 Z3092 108),Z7467,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z776,Z4306,Z776,Z776⟩,⟨(R u91 Z1597 91),Z5192,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2474 108),Z6898,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3270,Z7755,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z979 91),Z4514,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),Z5696,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2667,Z7078,Z2667,Z2667⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨(R u8 Z1209 8),Z4666,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2250 108),(R (R Z6742 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u56 Z2874 56),Z7278,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z684,Z4188,Z684,Z684⟩,⟨(R u30 Z1450 30),Z5106,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2379 u102 102),(R (R Z6821 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3143 121),Z7523,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4364,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1657,Z5356,Z1657,Z1657⟩,⟨Z2544,Z6926,Z2544,Z2544⟩,⟨Z3293,Z7791,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3719,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1028,Z4550,Z1028,Z1028⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5759,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2700,Z7114,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z550 91),Z4080,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4706,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2266 108),(R (R Z6760 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2933 121),Z7335,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z712,Z4230,Z712,Z712⟩,⟨(R u30 Z1509 30),Z5135,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2427,(R (R Z6850 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3196,(R (R Z7594 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨(R Z827 u72 72),Z4402,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1762,Z5403,Z1762,Z1762⟩,⟨Z2580,(R (R Z6965 u21 21) u85 85),Z2580,Z2580⟩,⟨Z3331,Z7841,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z916,Z4448,Z916,Z916⟩,⟨Z1847,Z5472,Z1847,Z1847⟩,⟨Z2626,Z7008,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z368 8),Z3787,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4596,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u108 Z2147 108),Z5854,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7173,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z4126,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1380 91),Z5072,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R (R Z6787 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),Z7426,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,Z4278,Z759,Z759⟩,⟨(R u27 Z1565 27),Z5172,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2461 u44 44),(R (R Z6878 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3257,Z7674,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3568,Z35,Z35⟩,⟨Z934,Z4484,Z934,Z934⟩,⟨(R u101 Z1903 101),Z5637,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2654 56),Z7037,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z475,Z3862,Z475,Z475⟩,⟨(R Z1195 u85 85),Z4638,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z6728 u4 4) u68 68),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u56 Z2862 56),Z7211,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z672,Z4158,Z672,Z672⟩,⟨(R u27 Z1404 27),Z5089,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2354,(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),Z2354,Z2354⟩,⟨(R u108 Z3097 108),Z7478,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z780,Z4316,Z780,Z780⟩,⟨Z1631,Z5221,Z1631,Z1631⟩,⟨(R u108 Z2478 108),Z6907,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3274,Z7762,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z4522,Z989,Z989⟩,⟨(R u37 Z1970 37),Z5710,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2681,Z7091,Z2681,Z2681⟩⟩,⟨⟨Z508,Z4052,Z508,Z508⟩,⟨(R u8 Z1218 8),Z4674,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2254 108),(R (R Z6746 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u56 Z2878 56),Z7285,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u30 Z688 30),Z4202,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5112,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z2388,(R (R Z6826 u4 4) u68 68),Z2388,Z2388⟩,⟨Z3155,Z7543,Z3155,Z3155⟩⟩,⟨⟨Z804,Z4376,Z804,Z804⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5361,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2557,Z6934,Z2557,Z2557⟩,⟨Z3300,Z7804,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z3743,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1038 u68 68),Z4558,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2093 121),Z5769,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2734 101),Z7131,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z560,Z4088,Z560,Z560⟩,⟨(R Z1331 u25 25),Z4726,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2270 108),(R (R Z6764 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7366,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z720 u94 94),Z4242,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1513 30),Z5148,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2433 u103 103),(R (R Z6855 u4 4) u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3206 u94 94),(R (R Z7611 u21 21) u85 85),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u1 Z840 1),Z4416,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1787,Z5431,Z1787,Z1787⟩,⟨Z2585,(R (R Z6969 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3341,Z7850,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z4460,Z922,Z922⟩,⟨(R u108 Z1855 108),Z5493,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2639,Z7013,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z377 8),Z3816,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R Z1147 u94 94),Z4604,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2154 108),(R (R Z6714 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u56 Z2813 56),Z7182,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z643,Z4134,Z643,Z643⟩,⟨(R u91 Z1390 91),Z5076,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R (R Z6791 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3052,Z7450,Z3052,Z3052⟩⟩,⟨⟨Z765,Z4286,Z765,Z765⟩,⟨(R u91 Z1580 91),Z5178,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2466 108),Z6884,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R Z3262 u123 123),Z7736,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z945 27),Z4492,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1908 37),Z5669,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u56 Z2659 56),Z7047,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,⟨Z1199,Z4646,Z1199,Z1199⟩,⟨(R u108 Z2198 108),(R (R Z6732 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u56 Z2866 56),Z7251,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z676,Z4166,Z676,Z676⟩,⟨(R u91 Z1424 91),Z5093,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,(R (R (R (R Z6812 u4 4) u21 21) u68 68) u85 85),Z2361,Z2361⟩,⟨(R u57 Z3106 57),(R (R Z7489 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z784,Z4332,Z784,Z784⟩,⟨Z1649,Z5301,Z1649,Z1649⟩,⟨Z2485,Z6913,Z2485,Z2485⟩,⟨(R u56 Z3278 56),Z7771,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3661,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1012 u4 4),Z4530,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z2011,Z5737,Z2011,Z2011⟩,⟨Z2688,(R (R Z7099 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,⟨Z1228,Z4686,Z1228,Z1228⟩,⟨(R u108 Z2258 108),(R (R Z6750 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u56 Z2882 56),Z7297,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z698,Z4212,Z698,Z698⟩,⟨(R u30 Z1501 30),Z5116,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2403,(R (R Z6840 u4 4) u68 68),Z2403,Z2403⟩,⟨(R u30 Z3173 30),(R (R Z7569 u21 21) u85 85),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z810,Z4384,Z810,Z810⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨Z2568,Z6940,Z2568,Z2568⟩,⟨Z3309,Z7810,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3749,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1095,Z4568,Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z5777,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2753,Z7141,Z2753,Z2753⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4096,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R (R Z1354 u89 89) u94 94),Z4905,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u108 Z2274 108),(R (R Z6769 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2949 57),Z7376,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨(R u30 Z1517 30),Z5152,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2438,(R (R Z6860 u4 4) u68 68),Z2438,Z2438⟩,⟨(R Z3210 u94 94),(R (R Z7624 u21 21) u85 85),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z883,Z4424,Z883,Z883⟩,⟨Z1811,Z5441,Z1811,Z1811⟩,⟨Z2589,Z6976,Z2589,Z2589⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4468,Z926,Z926⟩,⟨(R Z1867 u68 68),Z5587,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2645 u123 123),Z7024,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1173,Z4616,Z1173,Z1173⟩,⟨(R u108 Z2158 108),(R (R (R (R Z6718 u4 4) u21 21) u68 68) u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2850,Z7196,Z2850,Z2850⟩⟩,⟨⟨Z656,Z4142,Z656,Z656⟩,⟨(R u27 Z1396 27),Z5080,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,(R (R Z6797 u4 4) u68 68),Z2341,Z2341⟩,⟨(R (R Z3076 u44 44) u59 59),Z7463,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z772,Z4294,Z772,Z772⟩,⟨(R u91 Z1590 91),Z5184,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2470,Z6891,Z2470,Z2470⟩,⟨(R u56 Z3266 56),Z7743,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z970 91),Z4506,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1912 37),Z5677,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2663,Z7062,Z2663,Z2663⟩⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨(R u8 Z1204 8),Z4654,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2207,(R (R Z6736 u4 4) u68 68),Z2207,Z2207⟩,⟨(R u56 Z2870 56),Z7263,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z680,Z4180,Z680,Z680⟩,⟨(R u91 Z1428 91),Z5100,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,(R (R (R (R Z6816 u4 4) u21 21) u68 68) u85 85),Z2371,Z2371⟩,⟨(R u121 Z3136 121),Z7502,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z790,Z4348,Z790,Z790⟩,⟨(R Z1653 u94 94),Z5324,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2529 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3282 56),Z7775,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3708,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1016,Z4542,Z1016,Z1016⟩,⟨(R u56 (R u8 Z2031 8) 56),Z5752,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R Z2695 u120 120),Z7109,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4072,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1249 u120 120),Z4698,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2262 108),(R (R Z6755 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2923 57),Z7303,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z704,Z4220,Z704,Z704⟩,⟨(R u30 Z1505 30),Z5128,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2414,(R (R Z6845 u4 4) u68 68),Z2414,Z2414⟩,⟨Z3186,(R (R Z7575 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z819,Z4394,Z819,Z819⟩,⟨Z1737,Z5380,Z1737,Z1737⟩,⟨Z2574,Z6947,Z2574,Z2574⟩,⟨(R Z3314 u120 120),Z7814,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3761,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u30 Z1112 30),Z4580,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2126,Z5800,Z2126,Z2126⟩,⟨Z2771,Z7148,Z2771,Z2771⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4110,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5045,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u37 Z2285 37),(R (R Z6775 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),Z7401,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z4262,Z739,Z739⟩,⟨(R u30 Z1521 30),Z5158,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2445,(R (R Z6870 u4 4) u68 68),Z2445,Z2445⟩,⟨(R Z3234 u59 59),(R (R Z7630 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z898,Z4432,Z898,Z898⟩,⟨(R Z1817 u103 103),Z5454,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2593,Z6993,Z2593,Z2593⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4442,Z911,Z911⟩,⟨Z1830,Z5467,Z1830,Z1830⟩,⟨(R Z2619 u59 59),Z7001,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R u8 Z362 8),Z3776,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1134,Z4590,Z1134,Z1134⟩,⟨(R Z2141 u44 44),Z5841,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7167,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z604 108),Z4120,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1374 27),Z5067,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2311 101),(R (R Z6783 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2976 121),(R (R Z7415 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z755,Z4272,Z755,Z755⟩,⟨(R u27 Z1559 27),Z5165,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2456 u44 44),(R (R Z6875 u4 4) u68 68),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3247,Z7663,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4478,Z931,Z931⟩,⟨(R u101 Z1899 101),Z5608,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2651,Z7032,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨Z1184,Z4626,Z1184,Z1184⟩,⟨Z2163,(R (R Z6725 u4 4) u68 68),Z2163,Z2163⟩,⟨(R Z2858 u103 103),Z7207,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z669,Z4152,Z669,Z669⟩,⟨(R u27 Z1401 27),Z5086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2351,(R (R Z6803 u4 4) u68 68),Z2351,Z2351⟩,⟨(R u108 Z3094 108),Z7474,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z777,Z4308,Z777,Z777⟩,⟨(R u91 Z1598 91),Z5212,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2475,Z6901,Z2475,Z2475⟩,⟨Z3271,Z7756,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z4516,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),Z5699,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2675,Z7083,Z2675,Z2675⟩⟩,⟨⟨Z504,Z3922,Z504,Z504⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4668,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u108 Z2251 108),(R (R Z6743 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u56 Z2875 56),Z7279,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u30 Z685 30),Z4190,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1457 30),Z5107,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R Z2380 u102 102),(R (R Z6823 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3144 121),Z7525,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4366,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1658 u94 94),Z5357,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2551,Z6927,Z2551,Z2551⟩,⟨Z3294,Z7792,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z272,Z3721,Z272,Z272⟩,⟨Z1030,Z4552,Z1030,Z1030⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z5762,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u37 Z2703 37),Z7115,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z554 91),Z4082,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z4708,Z1307,Z1307⟩,⟨(R u108 Z2267 108),(R (R Z6761 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2939 121),Z7337,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z715,Z4232,Z715,Z715⟩,⟨(R u30 Z1510 30),Z5136,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2429 u103 103),(R (R Z6851 u4 4) u68 68),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3198,(R (R Z7596 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R Z828 u72 72),Z4404,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1763 u102 102),Z5405,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2581,(R (R Z6966 u21 21) u85 85),Z2581,Z2581⟩,⟨Z3335,Z7845,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z918,Z4450,Z918,Z918⟩,⟨(R u108 Z1849 108),Z5479,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2627,Z7010,Z2627,Z2627⟩⟩,⟨⟨(R u8 Z369 8),Z3789,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4598,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2148,Z5860,Z2148,Z2148⟩,⟨Z2806,Z7176,Z2806,Z2806⟩⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,⟨(R u91 Z1381 91),Z5073,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R (R Z6788 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),Z7432,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,Z4280,Z760,Z760⟩,⟨(R u27 Z1566 27),Z5175,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),(R (R Z6880 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3258 u123 123),Z7682,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z4486,Z935,Z935⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5641,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2656,Z7038,Z2656,Z2656⟩⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,⟨(R Z1196 u85 85),Z4640,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6729 u4 4) u68 68),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u56 Z2863 56),Z7214,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,⟨(R u91 Z1421 91),Z5090,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2355,(R (R (R (R Z6808 u4 4) u21 21) u68 68) u85 85),Z2355,Z2355⟩,⟨(R u108 Z3098 108),Z7482,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z781,Z4318,Z781,Z781⟩,⟨Z1640,Z5271,Z1640,Z1640⟩,⟨(R u108 Z2479 108),Z6909,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨(R u56 Z3275 56),Z7764,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1002,Z4524,Z1002,Z1002⟩,⟨(R u37 Z1971 37),Z5712,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2682,Z7092,Z2682,Z2682⟩⟩,⟨⟨Z509,Z4054,Z509,Z509⟩,⟨(R u56 Z1219 56),Z4676,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2255 108),(R (R Z6747 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u56 Z2879 56),Z7286,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z689,Z4204,Z689,Z689⟩,⟨(R (R Z1496 u89 89) u94 94),Z5113,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2389,(R (R Z6827 u4 4) u68 68),Z2389,Z2389⟩,⟨Z3158,Z7553,Z3158,Z3158⟩⟩,⟨⟨Z806,Z4378,Z806,Z806⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5363,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2560,Z6936,Z2560,Z2560⟩,⟨Z3302,Z7807,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z3745,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1039 u68 68),Z4562,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u121 Z2096 121),Z5771,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2738 101),Z7133,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z565,Z4090,Z565,Z565⟩,⟨Z1347,Z4728,Z1347,Z1347⟩,⟨(R u108 Z2271 108),(R (R Z6765 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2946,Z7368,Z2946,Z2946⟩⟩,⟨⟨(R Z721 u94 94),Z4244,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1514 30),Z5149,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2434 u103 103),(R (R Z6857 u4 4) u68 68),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3207 u94 94),(R (R Z7619 u21 21) u85 85),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u65 Z859 65),Z4418,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨Z2586,Z6972,Z2586,Z2586⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3509,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z923,Z4462,Z923,Z923⟩,⟨Z1856,Z5496,Z1856,Z1856⟩,⟨(R Z2641 u123 123),Z7014,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1148,Z4610,Z1148,Z1148⟩,⟨(R u108 Z2155 108),(R (R Z6715 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u56 Z2815 56),Z7186,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5077,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2330,(R (R Z6792 u4 4) u68 68),Z2330,Z2330⟩,⟨(R (R Z3073 u44 44) u59 59),Z7453,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z768,Z4288,Z768,Z768⟩,⟨(R u91 Z1584 91),Z5180,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2467 108),Z6885,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R Z3263 u123 123),Z7737,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z954 27),Z4496,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1909 37),Z5673,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u56 Z2660 56),Z7049,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z485,Z3874,Z485,Z485⟩,⟨(R Z1200 u85 85),Z4648,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2201 108),(R (R Z6733 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u56 Z2867 56),Z7252,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u30 Z677 30),Z4168,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1425 91),Z5095,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2362,(R (R (R (R Z6813 u4 4) u21 21) u68 68) u85 85),Z2362,Z2362⟩,⟨(R u57 Z3112 57),(R (R Z7493 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4342,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1650,Z5315,Z1650,Z1650⟩,⟨(R u57 Z2490 57),Z6915,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3279 56),Z7772,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3663,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1013 u4 4),Z4532,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u56 Z2028 56),Z5741,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨Z2689,(R (R Z7104 u21 21) u85 85),Z2689,Z2689⟩⟩,⟨⟨(R u27 Z518 27),Z4064,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1229,Z4688,Z1229,Z1229⟩,⟨(R u108 Z2259 108),(R (R (R (R Z6751 u4 4) u21 21) u68 68) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u56 Z2884 56),Z7298,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z699,Z4214,Z699,Z699⟩,⟨(R u30 Z1502 30),Z5120,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2404,(R (R Z6842 u4 4) u68 68),Z2404,Z2404⟩,⟨(R u30 Z3174 30),(R (R Z7570 u21 21) u85 85),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z813,Z4386,Z813,Z813⟩,⟨Z1726,Z5376,Z1726,Z1726⟩,⟨Z2570,Z6941,Z2570,Z2570⟩,⟨(R Z3311 u120 120),Z7811,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3750,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u30 Z1106 30),Z4570,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2109 121),Z5778,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2764 56),Z7144,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z588 u44 44),Z4098,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1355 u89 89) u94 94),Z4906,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u108 Z2275 108),(R (R Z6771 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2950 57),Z7383,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z726,Z4252,Z726,Z726⟩,⟨(R u30 Z1518 30),Z5154,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2439,(R (R Z6861 u4 4) u68 68),Z2439,Z2439⟩,⟨Z3211,(R (R Z7626 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z894,Z4426,Z894,Z894⟩,⟨(R Z1812 u103 103),Z5443,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2590,Z6978,Z2590,Z2590⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3515,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z4470,Z927,Z927⟩,⟨(R u37 Z1875 37),Z5591,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2646 u123 123),Z7026,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u65 Z441 65),Z3833,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1180,Z4618,Z1180,Z1180⟩,⟨(R u108 Z2159 108),(R (R Z6719 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7197,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z660,Z4144,Z660,Z660⟩,⟨(R u27 Z1397 27),Z5081,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,(R (R Z6798 u4 4) u68 68),Z2342,Z2342⟩,⟨(R (R Z3077 u44 44) u59 59),Z7464,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z773,Z4296,Z773,Z773⟩,⟨(R u91 Z1591 91),Z5185,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2471,Z6892,Z2471,Z2471⟩,⟨Z3267,Z7744,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z971 91),Z4508,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1913 37),Z5678,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u56 Z2664 56),(R (R Z7069 u21 21) u85 85),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,⟨Z1206,Z4656,Z1206,Z1206⟩,⟨Z2211,(R (R Z6738 u4 4) u68 68),Z2211,Z2211⟩,⟨(R u56 Z2871 56),Z7266,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u30 Z681 30),Z4182,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1429 91),Z5101,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,(R (R (R (R Z6817 u4 4) u21 21) u68 68) u85 85),Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z7504,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4358,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1654 u94 94),Z5328,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2532 121),Z6922,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,Z7783,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3715,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1019,Z4544,Z1019,Z1019⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z5755,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R Z2696 u120 120),Z7110,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4074,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4700,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2263 108),(R (R Z6756 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7304,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z706,Z4222,Z706,Z706⟩,⟨(R u30 Z1506 30),Z5129,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2418,(R (R Z6846 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3187,(R (R Z7576 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z822,Z4396,Z822,Z822⟩,⟨(R Z1759 u102 102),Z5383,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2577,Z6951,Z2577,Z2577⟩,⟨(R Z3315 u120 120),Z7815,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3762,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u30 Z1113 30),Z4582,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2135,Z5805,Z2135,Z2135⟩,⟨Z2778,Z7149,Z2778,Z2778⟩⟩,⟨⟨Z592,Z4112,Z592,Z592⟩,⟨(R u27 Z1364 27),Z5059,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2291 37),(R (R Z6777 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),Z7403,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z751,Z4264,Z751,Z751⟩,⟨(R u30 Z1526 30),Z5159,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2449,(R (R Z6871 u4 4) u68 68),Z2449,Z2449⟩,⟨Z3239,Z7644,Z3239,Z3239⟩⟩,⟨⟨Z901,Z4434,Z901,Z901⟩,⟨Z1818,Z5462,Z1818,Z1818⟩,⟨Z2594,Z6995,Z2594,Z2594⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4444,Z913,Z913⟩,⟨(R (R Z1842 u4 4) u44 44),Z5468,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2621,Z7005,Z2621,Z2621⟩⟩,⟨⟨(R u8 Z363 8),Z3784,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1137,Z4592,Z1137,Z1137⟩,⟨(R u108 Z2144 108),Z5850,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7168,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z4122,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5070,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2313 101),(R (R Z6784 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,Z4274,Z757,Z757⟩,⟨(R u27 Z1560 27),Z5169,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2457 u44 44),(R (R Z6876 u4 4) u68 68),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3251,Z7664,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,Z4480,Z932,Z932⟩,⟨(R u101 Z1901 101),Z5612,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2652 56),Z7035,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,⟨Z1193,Z4628,Z1193,Z1193⟩,⟨Z2168,(R (R Z6726 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u56 Z2860 56),Z7209,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z670,Z4154,Z670,Z670⟩,⟨(R u27 Z1402 27),Z5087,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2352,(R (R Z6804 u4 4) u68 68),Z2352,Z2352⟩,⟨(R u108 Z3095 108),Z7475,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z778,Z4310,Z778,Z778⟩,⟨Z1606,Z5214,Z1606,Z1606⟩,⟨Z2476,Z6902,Z2476,Z2476⟩,⟨(R u56 Z3272 56),Z7758,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z982 91),Z4518,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),Z5705,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2676,Z7085,Z2676,Z2676⟩⟩,⟨⟨Z506,Z3930,Z506,Z506⟩,⟨(R u56 Z1214 56),Z4670,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2252 108),(R (R Z6744 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u56 Z2876 56),Z7280,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z686,Z4192,Z686,Z686⟩,⟨Z1489,Z5108,Z1489,Z1489⟩,⟨(R Z2381 u102 102),(R (R Z6824 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3149 121),Z7527,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z796,Z4368,Z796,Z796⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5358,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2553,Z6928,Z2553,Z2553⟩,⟨Z3296,Z7793,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z290,Z3722,Z290,Z290⟩,⟨Z1033,Z4554,Z1033,Z1033⟩,⟨Z2064,Z5766,Z2064,Z2064⟩,⟨(R u101 Z2729 101),Z7116,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z555 91),Z4084,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1319 30),Z4722,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u108 Z2268 108),(R (R Z6762 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2940 121),Z7357,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4234,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1511 30),Z5137,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2430 u103 103),(R (R Z6852 u4 4) u68 68),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3201,(R (R Z7601 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R Z829 u72 72),Z4412,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1765,Z5406,Z1765,Z1765⟩,⟨Z2583,(R (R Z6967 u21 21) u85 85),Z2583,Z2583⟩,⟨Z3337,Z7847,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z4452,Z920,Z920⟩,⟨Z1850,Z5481,Z1850,Z1850⟩,⟨Z2630,Z7011,Z2630,Z2630⟩⟩,⟨⟨(R u8 Z373 8),Z3792,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4600,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2150,Z5872,Z2150,Z2150⟩,⟨(R u56 Z2808 56),Z7178,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,⟨(R u91 Z1387 91),Z5074,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R (R Z6789 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2981 121),Z7445,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,Z4282,Z761,Z761⟩,⟨(R u27 Z1571 27),Z5176,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2463,(R (R Z6881 u4 4) u68 68),Z2463,Z2463⟩,⟨(R Z3259 u123 123),Z7683,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z4488,Z936,Z936⟩,⟨(R u37 Z1906 37),Z5656,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2657,Z7043,Z2657,Z2657⟩⟩,⟨⟨Z480,Z3864,Z480,Z480⟩,⟨(R Z1197 u85 85),Z4642,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6730 u4 4) u68 68),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u56 Z2864 56),(R (R Z7222 u21 21) u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u30 Z674 30),Z4162,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1422 91),Z5091,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,(R (R (R (R Z6809 u4 4) u21 21) u68 68) u85 85),Z2358,Z2358⟩,⟨(R Z3100 u123 123),Z7483,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u8 Z782 8),Z4320,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1641,Z5274,Z1641,Z1641⟩,⟨(R u108 Z2480 108),Z6911,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3276,Z7765,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1010 u4 4),Z4526,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1972 37),Z5735,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2683,(R (R Z7095 u21 21) u85 85),Z2683,Z2683⟩⟩,⟨⟨Z510,Z4056,Z510,Z510⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4682,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u108 Z2256 108),(R (R Z6748 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u56 Z2880 56),Z7289,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u30 Z690 30),Z4208,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5114,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨Z2392,(R (R Z6828 u4 4) u68 68),Z2392,Z2392⟩,⟨Z3161,Z7558,Z3161,Z3161⟩⟩,⟨⟨Z807,Z4380,Z807,Z807⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5366,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2562,Z6937,Z2562,Z2562⟩,⟨Z3303,Z7808,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z3746,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1040 u68 68),Z4564,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u121 Z2100 121),Z5774,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2740 101),Z7134,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z566,Z4092,Z566,Z566⟩,⟨Z1349,Z4730,Z1349,Z1349⟩,⟨(R u108 Z2272 108),(R (R (R (R Z6766 u4 4) u21 21) u68 68) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2947 57),Z7371,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z722 u94 94),Z4246,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1515 30),Z5150,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2435,(R (R Z6858 u4 4) u68 68),Z2435,Z2435⟩,⟨(R Z3208 u94 94),(R (R Z7622 u21 21) u85 85),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u65 Z866 65),Z4420,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1799,Z5433,Z1799,Z1799⟩,⟨Z2587,Z6973,Z2587,Z2587⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4464,Z924,Z924⟩,⟨(R u108 Z1858 108),Z5500,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2642 u123 123),Z7022,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u1 Z411 1),Z3828,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1158,Z4612,Z1158,Z1158⟩,⟨(R u108 Z2156 108),(R (R Z6716 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2824,Z7192,Z2824,Z2824⟩⟩,⟨⟨Z647,Z4138,Z647,Z647⟩,⟨Z1394,Z5078,Z1394,Z1394⟩,⟨Z2339,(R (R (R (R Z6793 u4 4) u21 21) u68 68) u85 85),Z2339,Z2339⟩,⟨(R Z3074 u59 59),Z7457,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z770,Z4290,Z770,Z770⟩,⟨(R u91 Z1585 91),Z5181,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2468 108),Z6886,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3264,Z7739,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),Z4502,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1910 37),Z5674,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2661,Z7051,Z2661,Z2661⟩⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨Z1201,Z4650,Z1201,Z1201⟩,⟨(R u108 Z2203 108),(R (R Z6734 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u56 Z2868 56),Z7253,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z678,Z4172,Z678,Z678⟩,⟨(R u91 Z1426 91),Z5096,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,(R (R (R (R Z6814 u4 4) u21 21) u68 68) u85 85),Z2367,Z2367⟩,⟨(R u57 Z3118 57),(R (R Z7498 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4344,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1651,Z5317,Z1651,Z1651⟩,⟨(R u121 Z2516 121),Z6916,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,Z7773,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3666,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1014 u4 4),Z4534,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u8 Z2029 8),Z5750,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2693,(R (R Z7106 u21 21) u85 85),Z2693,Z2693⟩⟩,⟨⟨(R u27 Z522 27),Z4068,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,Z4690,Z1232,Z1232⟩,⟨(R u108 Z2260 108),(R (R Z6752 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u56 Z2885 56),Z7299,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z701,Z4216,Z701,Z701⟩,⟨(R u30 Z1503 30),Z5125,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2406,(R (R Z6843 u4 4) u68 68),Z2406,Z2406⟩,⟨(R u30 Z3178 30),(R (R Z7572 u21 21) u85 85),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z815,Z4388,Z815,Z815⟩,⟨Z1734,Z5377,Z1734,Z1734⟩,⟨Z2571,Z6942,Z2571,Z2571⟩,⟨(R Z3312 u120 120),Z7812,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3752,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u30 Z1109 30),Z4572,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2112,Z5780,Z2112,Z2112⟩,⟨(R u56 Z2766 56),Z7146,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4102,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R (R Z1356 u89 89) u94 94),Z4914,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2276,(R (R Z6773 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z7384,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,Z4256,Z728,Z728⟩,⟨(R u30 Z1519 30),Z5155,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2443,(R (R Z6862 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3219,(R (R Z7627 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z896,Z4428,Z896,Z896⟩,⟨(R Z1813 u103 103),Z5444,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2591,Z6979,Z2591,Z2591⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,Z4472,Z928,Z928⟩,⟨(R u37 Z1885 37),Z5596,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2647,Z7027,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z443 65),Z3835,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1181,Z4620,Z1181,Z1181⟩,⟨Z2160,(R (R Z6721 u4 4) u68 68),Z2160,Z2160⟩,⟨(R (R Z2855 u103 103) u120 120),Z7198,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z665,Z4146,Z665,Z665⟩,⟨(R u27 Z1398 27),Z5082,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,(R (R Z6800 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3089,Z7465,Z3089,Z3089⟩⟩,⟨⟨Z774,Z4302,Z774,Z774⟩,⟨(R u91 Z1592 91),Z5190,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2472 108),Z6895,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3268,Z7745,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z973 91),Z4510,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1914 37),Z5691,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u56 Z2665 56),Z7072,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z498,Z3884,Z498,Z498⟩,⟨(R u8 Z1207 8),Z4662,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2214,(R (R Z6739 u4 4) u68 68),Z2214,Z2214⟩,⟨(R u56 Z2872 56),Z7267,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z682,Z4184,Z682,Z682⟩,⟨(R u91 Z1430 91),Z5103,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2376 u102 102),(R (R Z6819 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3138 121),Z7506,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4360,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1655 u94 94),Z5342,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2537,Z6923,Z2537,Z2537⟩,⟨(R u56 Z3284 56),Z7787,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3716,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1022,Z4546,Z1022,Z1022⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5756,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2698 u120 120),Z7112,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4076,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4702,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2264 108),(R (R Z6758 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2931 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z708,Z4226,Z708,Z708⟩,⟨(R u30 Z1507 30),Z5131,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2420,(R (R Z6847 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3192,(R (R Z7589 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R Z824 u72 72),Z4398,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1760 u102 102),Z5388,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2578,(R (R Z6959 u21 21) u85 85),Z2578,Z2578⟩,⟨(R Z3316 u120 120),Z7836,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3763,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1114,Z4584,Z1114,Z1114⟩,⟨Z2137,Z5814,Z2137,Z2137⟩,⟨Z2784,Z7150,Z2784,Z2784⟩⟩,⟨⟨(R u108 Z595 108),Z4114,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1365 27),Z5063,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),(R (R Z6779 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),Z7407,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z752,Z4266,Z752,Z752⟩,⟨Z1553,Z5162,Z1553,Z1553⟩,⟨Z2450,(R (R Z6872 u4 4) u68 68),Z2450,Z2450⟩,⟨Z3240,Z7652,Z3240,Z3240⟩⟩,⟨⟨Z908,Z4436,Z908,Z908⟩,⟨Z1819,Z5464,Z1819,Z1819⟩,⟨Z2600,Z6996,Z2600,Z2600⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z914,Z4446,Z914,Z914⟩,⟨(R u108 Z1846 108),Z5470,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2623,Z7007,Z2623,Z2623⟩⟩,⟨⟨(R u8 Z367 8),Z3786,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1140,Z4594,Z1140,Z1140⟩,⟨(R u108 Z2145 108),Z5851,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2804 u102 102),Z7170,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u108 Z610 108),Z4124,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1379 91),Z5071,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R Z6785 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),(R (R Z7419 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z758,Z4276,Z758,Z758⟩,⟨(R u27 Z1564 27),Z5171,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2460 u44 44),(R (R Z6877 u4 4) u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3252,Z7665,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,Z4482,Z933,Z933⟩,⟨(R u101 Z1902 101),Z5636,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2653 56),Z7036,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1194,Z4630,Z1194,Z1194⟩,⟨Z2170,(R (R Z6727 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u56 Z2861 56),Z7210,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨(R u27 Z1403 27),Z5088,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2353,(R (R Z6805 u4 4) u68 68),Z2353,Z2353⟩,⟨Z3096,Z7476,Z3096,Z3096⟩⟩,⟨⟨(R u8 Z779 8),Z4312,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1620 30),Z5215,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2477,Z6905,Z2477,Z2477⟩,⟨(R u56 Z3273 56),Z7759,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z4520,Z985,Z985⟩,⟨(R u37 Z1969 37),Z5708,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2677,Z7087,Z2677,Z2677⟩⟩,⟨⟨Z507,Z4050,Z507,Z507⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4672,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u108 Z2253 108),(R (R Z6745 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u56 Z2877 56),Z7282,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u30 Z687 30),Z4200,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z5109,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨Z2382,(R (R Z6825 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7540,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4372,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5360,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2554,(R (R Z6933 u21 21) u85 85),Z2554,Z2554⟩,⟨Z3297,Z7803,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3742,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1036 u68 68),Z4556,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u57 Z2067 57),Z5768,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2732 101),Z7129,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z557 91),Z4086,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1324 30),Z4724,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2269 108),(R (R Z6763 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2942 121),Z7358,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z719,Z4236,Z719,Z719⟩,⟨(R u30 Z1512 30),Z5146,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2432 u103 103),(R (R Z6853 u4 4) u68 68),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3205,(R (R Z7609 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u1 Z833 1),Z4414,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1773,Z5409,Z1773,Z1773⟩,⟨Z2584,(R (R Z6968 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3339,Z7849,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z4458,Z921,Z921⟩,⟨(R u108 Z1852 108),Z5487,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2632,Z7012,Z2632,Z2632⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3813,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4602,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2152,(R (R Z6713 u4 4) u68 68),Z2152,Z2152⟩,⟨(R u56 Z2811 56),Z7180,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z640,Z4132,Z640,Z640⟩,⟨(R u91 Z1388 91),Z5075,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R (R Z6790 u4 4) u68 68),Z2325,Z2325⟩,⟨(R u121 Z2982 121),Z7448,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z764,Z4284,Z764,Z764⟩,⟨(R u27 Z1572 27),Z5177,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2465,(R (R Z6882 u4 4) u68 68),Z2465,Z2465⟩,⟨(R Z3260 u123 123),Z7685,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),Z4490,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1907 37),Z5661,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u56 Z2658 56),Z7045,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨(R Z1198 u85 85),Z4644,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2197 108),(R (R Z6731 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u56 Z2865 56),Z7232,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,⟨(R u91 Z1423 91),Z5092,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2359,(R (R (R (R Z6810 u4 4) u21 21) u68 68) u85 85),Z2359,Z2359⟩,⟨Z3105,Z7486,Z3105,Z3105⟩⟩,⟨⟨Z783,Z4324,Z783,Z783⟩,⟨Z1642,Z5275,Z1642,Z1642⟩,⟨Z2481,Z6912,Z2481,Z2481⟩,⟨Z3277,Z7767,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1011,Z4528,Z1011,Z1011⟩,⟨(R u37 Z1974 37),Z5736,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2687,(R (R Z7097 u21 21) u85 85),Z2687,Z2687⟩⟩,⟨⟨Z511,Z4058,Z511,Z511⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4684,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u108 Z2257 108),(R (R Z6749 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u56 Z2881 56),(R (R Z7294 u21 21) u85 85),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u30 Z691 30),Z4210,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5115,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2401,(R (R Z6839 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3172,Z7565,Z3172,Z3172⟩⟩,⟨⟨Z809,Z4382,Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5373,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2563,Z6938,Z2563,Z2563⟩,⟨Z3306,Z7809,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z300,Z3747,Z300,Z300⟩,⟨(R Z1041 u68 68),Z4566,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u121 Z2102 121),Z5776,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2748 u85 85),Z7137,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨(R u108 Z2273 108),(R (R Z6767 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2948 57),Z7372,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4248,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1516 30),Z5151,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2437,(R (R Z6859 u4 4) u68 68),Z2437,Z2437⟩,⟨(R Z3209 u94 94),(R (R Z7623 u21 21) u85 85),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4422,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1801,Z5436,Z1801,Z1801⟩,⟨Z2588,Z6974,Z2588,Z2588⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4466,Z925,Z925⟩,⟨(R u108 Z1861 108),Z5575,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2644 u123 123),Z7023,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1170 u21 21),Z4614,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2157 108),(R (R Z6717 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2845,Z7194,Z2845,Z2845⟩⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,⟨(R u27 Z1395 27),Z5079,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2340,(R (R Z6796 u4 4) u68 68),Z2340,Z2340⟩,⟨(R (R Z3075 u44 44) u59 59),Z7462,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z771,Z4292,Z771,Z771⟩,⟨(R u91 Z1586 91),Z5182,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2469,(R (R Z6888 u21 21) u85 85),Z2469,Z2469⟩,⟨Z3265,Z7742,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),Z4504,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1911 37),Z5675,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2662,Z7056,Z2662,Z2662⟩⟩,⟨⟨Z491,Z3880,Z491,Z491⟩,⟨Z1202,Z4652,Z1202,Z1202⟩,⟨(R u108 Z2205 108),(R (R (R (R Z6735 u4 4) u21 21) u68 68) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u56 Z2869 56),Z7255,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u30 Z679 30),Z4178,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1427 91),Z5099,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2368,(R (R (R (R Z6815 u4 4) u21 21) u68 68) u85 85),Z2368,Z2368⟩,⟨(R u121 Z3132 121),(R (R Z7499 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4346,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1652,Z5322,Z1652,Z1652⟩,⟨(R u121 Z2525 121),Z6917,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3281 56),Z7774,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3707,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1015 u4 4),Z4536,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z5751,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R Z2694 u120 120),Z7108,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4070,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1238,Z4692,Z1238,Z1238⟩,⟨(R u108 Z2261 108),(R (R Z6754 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2915 57),Z7301,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z702,Z4218,Z702,Z702⟩,⟨(R u30 Z1504 30),Z5127,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2411,(R (R Z6844 u4 4) u68 68),Z2411,Z2411⟩,⟨Z3179,(R (R Z7573 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z816,Z4392,Z816,Z816⟩,⟨Z1735,Z5379,Z1735,Z1735⟩,⟨Z2573,Z6943,Z2573,Z2573⟩,⟨Z3313,Z7813,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3756,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u30 Z1110 30),Z4578,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2117,Z5788,Z2117,Z2117⟩,⟨(R u56 Z2768 56),Z7147,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4104,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1357 u89 89),Z4988,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u37 Z2278 37),(R (R Z6774 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),Z7385,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z733,Z4260,Z733,Z733⟩,⟨(R u30 Z1520 30),Z5156,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2444,(R (R Z6869 u4 4) u68 68),Z2444,Z2444⟩,⟨(R Z3233 u59 59),(R (R Z7629 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z897,Z4430,Z897,Z897⟩,⟨(R Z1814 u103 103),Z5452,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2592,Z6980,Z2592,Z2592⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3539,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z929,Z4474,Z929,Z929⟩,⟨(R u37 Z1888 37),Z5601,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u56 Z2648 56),Z7030,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,Z4622,Z1182,Z1182⟩,⟨Z2161,(R (R Z6722 u4 4) u68 68),Z2161,Z2161⟩,⟨(R (R Z2856 u103 103) u120 120),Z7200,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z666,Z4148,Z666,Z666⟩,⟨(R u27 Z1399 27),Z5083,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,(R (R Z6801 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u108 Z3090 108),Z7466,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z775,Z4304,Z775,Z775⟩,⟨(R u91 Z1596 91),Z5191,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2473 108),Z6897,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u56 Z3269 56),Z7746,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z977 91),Z4512,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1915 37),Z5695,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u56 Z2666 56),Z7074,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨(R u56 Z1208 56),Z4664,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2222 u123 123),(R (R Z6740 u4 4) u68 68),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u56 Z2873 56),Z7268,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u30 Z683 30),Z4186,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1446,Z5105,Z1446,Z1446⟩,⟨(R Z2377 u102 102),(R (R Z6820 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3142 121),Z7510,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z793,Z4362,Z793,Z793⟩,⟨(R Z1656 u94 94),Z5354,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2541,Z6924,Z2541,Z2541⟩,⟨Z3291,Z7789,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z247,Z3718,Z247,Z247⟩,⟨Z1026,Z4548,Z1026,Z1026⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z5758,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R Z2699 u120 120),Z7113,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4078,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4704,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2265 108),(R (R Z6759 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2932 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,Z4228,Z710,Z710⟩,⟨(R u30 Z1508 30),Z5132,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2421,(R (R Z6848 u4 4) u68 68),Z2421,Z2421⟩,⟨Z3195,(R (R Z7593 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R Z825 u72 72),Z4400,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1761 u102 102),Z5401,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2579,(R (R Z6962 u21 21) u85 85),Z2579,Z2579⟩,⟨Z3321,Z7839,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3764,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u30 Z1115 30),Z4586,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2138 u44 44),Z5826,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2797,Z7159,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z598 108),Z4116,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1371 27),Z5065,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2307 101),(R (R (R (R Z6780 u4 4) u21 21) u68 68) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),Z7408,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z753,Z4268,Z753,Z753⟩,⟨(R u27 Z1554 27),Z5163,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,(R (R Z6873 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3245,Z7661,Z3245,Z3245⟩⟩,⟨⟨Z909,Z4438,Z909,Z909⟩,⟨Z1821,Z5465,Z1821,Z1821⟩,⟨(R Z2616 u59 59),Z6997,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32899 ok32899)
