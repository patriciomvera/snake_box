import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s35827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7305793448880598712356) (lf 57349)) (node (lf 855780697969049742) (lf 1026938372113596502) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906611405) (lf 8486367067296275890234) (lf 15906611405) (lf 15906611405)) (node (lf 8657969261) (lf 990900775847247923) (lf 8657969261) (lf 8657969261))) (node (node (lf 1171471) (lf 3506553) (lf 846773494351364144) (lf 1171471)) (node (lf 93696104730989123072213014) (lf 783720903631814684) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038163) (lf 9372026979807314968678) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 936826793187688462) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 1116979578335592478) (lf 8707800059272789360708) (lf 102815008792731)) (node (lf 103916399665325) (lf 8486529186987256873000) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 891794094777851924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985919) (lf 7305649324896429572116) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 125905424130211) (lf 963877534721294388) (lf 125905424130211) (lf 125905424130211)) (node (lf 1728707) (lf 1144052855360962684) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 122052099334186) (lf 6778593321) (lf 6778593321)) (node (lf 3293455) (lf 84669777657882) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3293521) (lf 8707854084876131860516) (lf 1138823)) (node (lf 11216124835161333678120) (lf 139651063988320) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 13893165199) (lf 1135012667535917120) (lf 13893165199) (lf 13893165199)) (node (lf 132506990543024) (lf 1153035862406725683) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1812111379) (lf 107212852920344) (lf 8191291214212866113584) (lf 1812111379)) (node (lf 3825639449) (lf 8855247889082935050268) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 16576790579) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 7305757407988951777294) (lf 8523833403) (lf 8523833403))) (node (node (lf 51131384569877) (lf 95669055479854) (lf 8707854103567829532742) (lf 51131384569877)) (node (lf 9298023808194401697948) (lf 864790096044884020) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1585337444088922192) (lf 1112496870435356698) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70927023743041) (lf 7231916391796985692180) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1368103) (lf 1026922978950807610) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9150485876150976970798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266859) (lf 891809491229130800) (lf 8255266859) (lf 8255266859)) (node (lf 3244315) (lf 846761399723458586) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 891816085010481194) (lf 4630683653)) (node (lf 1466419) (lf 1117024662070427760) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 7674512145478718750734) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 136352529055768) (lf 8191237177614407335996) (lf 46732801187861)) (node (lf 33539064422427) (lf 9371981903129110954012) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057755) (lf 1112492471583473678) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 8191246159524894654478) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671579279) (lf 131952939196528) (lf 1153035862406971472) (lf 10671579279)) (node (lf 17114341567) (lf 1080969475228827712) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 846766893926080548) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358969585) (lf 8117450179329202356244) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 97318121824421) (lf 1026926277485690944) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646791) (lf 9150620984139798331438) (lf 1646791) (lf 1646791)) (node (lf 139104396091621) (lf 1153057306105086000) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326251) (lf 936833392271032346) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3211631) (lf 999913472794427434) (lf 1368199)) (node (lf 101716973625493) (lf 125355869110296) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 1117024657037197408) (lf 14295916693) (lf 14295916693)) (node (lf 8389566517) (lf 9445426598155821203470) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 1026906486276390940) (lf 990895279497248828) (lf 14429708439)) (node (lf 33539064504349) (lf 7084333443002902364200) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 1112518859862933518) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 1062927584767868942) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1573022) (lf 107214061436974) (lf 1573022) (lf 1573022)) (node (lf 12953575613) (lf 126455380754528) (lf 12953575613) (lf 12953575613)) (node (lf 1108012517094375590) (lf 98417297440804) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293443) (lf 9445723839029763080212) (lf 3293443) (lf 3293443))) (node (node (lf 130304812884133) (lf 1080973874818842696) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679499) (lf 8486367063997741006900) (lf 1679499) (lf 1679499)) (node (lf 69826438291503) (lf 936856486645727300) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309885) (lf 1153011673150603300) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 8707745998485074772004) (lf 155655)) (node (lf 855780697969049742) (lf 1144031966183538774) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449747535) (lf 9298122885732774887482) (lf 7449747535) (lf 7449747535)) (node (lf 70926084186161) (lf 1153030368271532102) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9961593105864873598982) (lf 3375485) (lf 8117450194722365145136) (lf 9961593105864873598982)) (node (lf 1515671) (lf 963864888726962204) (lf 1515671) (lf 1515671)) (node (lf 14430036119) (lf 9372081028500401651824) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 78072707891214) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 107213927809064) (lf 8707854102468317904964) (lf 8043618172539944263818)) (node (lf 106115557138605) (lf 9150620980841263448104) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144036915530088654) (lf 1062930883168067604) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099733975230) (lf 8707601874500905631764) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552453) (lf 1026927929504596020) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910847266882) (lf 8486313017503677579310) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8120770601) (lf 12013387818) (lf 8120770601) (lf 8120770601)) (node (lf 3490065) (lf 7305703371390492999706) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3408215) (lf 9445732855025110859812) (lf 1204363)) (node (lf 106114751783081) (lf 1080989267981631588) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510223433) (lf 8855473088855513284672) (lf 6510223433) (lf 6510223433)) (node (lf 1007733) (lf 120953661784115) (lf 1007733) (lf 1007733))) (node (node (lf 10403094675) (lf 107214463729688) (lf 8191345257408394657840) (lf 10403094675)) (node (lf 8120705081) (lf 8855301932278463594524) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 1112470481350590478) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 8707709957593427836942) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345243) (lf 107214867365946) (lf 999907976310145094) (lf 14832345243)) (node (lf 1564735) (lf 1026919682630516788) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1112503467505221658) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 8191147083631627206676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745435815) (lf 1080971125435793466) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 9298113871936450363438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478821) (lf 1112503468981616688) (lf 68726792478821) (lf 68726792478821)) (node (lf 3359007) (lf 8117450182627737239578) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3490145) (lf 891820483057057834) (lf 1613957)) (node (lf 417811) (lf 1144046259834699888) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 9150666034429723279432) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 666610817558544398) (lf 2056403) (lf 2056403))) (node (node (lf 954848892909928580) (lf 94568470110236) (lf 7674737350748855124028) (lf 954848892909928580)) (node (lf 105016045559963) (lf 9298275991627431346204) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 891811142040076302) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 8117504219226196017166) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14966579351) (lf 136352529481848) (lf 1062971565232980062) (lf 14966579351)) (node (lf 12819226783) (lf 1026930677746794568) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 936838887815667748) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224751809) (lf 7674737328758622568468) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11879653541) (lf 1080969473014235200) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 9372026949020989390894) (lf 1712329) (lf 1712329)) (node (lf 139104127590573) (lf 936852088599216188) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391797) (lf 999883787054333978) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3309935) (lf 999920069864292394) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 1135006070465789976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 1144050653250650208) (lf 14832803989) (lf 14832803989)) (node (lf 16980582645) (lf 7231862345302922264590) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038683667218452) (lf 1116999920441557020) (lf 9445732868219250393148) (lf 1261038683667218452)) (node (lf 68723839311925) (lf 8486285992607378423848) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 1152999578522771470) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 6493947549655459119124) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11208532131) (lf 1035935128356700206) (lf 11208532131) (lf 11208532131)) (node (lf 12953559225) (lf 139649520484448) (lf 12953559225) (lf 12953559225)) (node (lf 6913040425) (lf 98418102239274) (lf 6913040425) (lf 6913040425)) (node (lf 3514795) (lf 738675004102967322) (lf 3514795) (lf 3514795))) (node (node (lf 129754989961380) (lf 1144024269602144328) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695883) (lf 9298122882434240004148) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332299202606) (lf 999906881429028932) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3440961) (lf 7674638258362913259556) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 8117459195324550135844) (lf 548883)) (node (lf 3288719401) (lf 126456924258400) (lf 3288719401) (lf 3288719401)) (node (lf 5302181903) (lf 9298194943326812946490) (lf 5302181903) (lf 5302181903)) (node (lf 7583965233) (lf 999913472794427443) (lf 7583965233) (lf 7583965233))) (node (node (lf 927837190347636870) (lf 3539325) (lf 9445615768031868780592) (lf 927837190347636870)) (node (lf 1564839) (lf 1080958479038808092) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 135800021213210) (lf 16711868617) (lf 16711868617)) (node (lf 17249018101) (lf 7305703364793423233038) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378261) (lf 107213658783784) (lf 1062957271581818948) (lf 1946378261)) (node (lf 139101174472877) (lf 864786797510000686) (lf 139101174472877) (lf 139101174472877)) (node (lf 1144036915261587614) (lf 738675004706947098) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70927023841401) (lf 846758097832984596) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229502117) (lf 1116999922052169780) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 8412580084404233699374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605658472488) (lf 846773490995847216) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3375385) (lf 8707655920994969059354) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3178845) (lf 846773490995822634) (lf 1597587)) (node (lf 132503030833321) (lf 1135032463510175844) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118984) (lf 9372026958916594040896) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 679987) (lf 140754065293422) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 116561319460888) (lf 999895881682239536) (lf 14161240211)) (node (lf 12953526453) (lf 8855401011470265925660) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 806234502782550030) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 7674728318260832927758) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345237) (lf 116561320181844) (lf 8707854109065387671632) (lf 14832345237)) (node (lf 8523358271) (lf 1144013272942362676) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 98416626352154) (lf 7315693605) (lf 7315693605)) (node (lf 70926621089889) (lf 7674692292762348781588) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15503515811) (lf 1135014320964337722) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 1116988373153349678) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441600868458) (lf 999897535378866224) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326245) (lf 7674737332057157451802) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1062957271447273514) (lf 1105927)) (node (lf 1466515) (lf 1144050657881211000) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 8855473099850629562452) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 6936669404126758780942) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519248516) (lf 878300893853155356) (lf 9445624781828193304636) (lf 954862087519248516)) (node (lf 1126004373065261234) (lf 1080958479173025822) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441861204) (lf 1112503466699915278) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 9445669792535699652622) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076303) (lf 139651064365182) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567481) (lf 1135017068803883080) (lf 70922862567481) (lf 70922862567481)) (node (lf 1099008066820014244) (lf 990890335318802468) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1157564759124410560) (lf 891794097462362132) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1342104577880973346) (lf 1135012668542779456) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 745539) (lf 837768493180338228) (lf 745539) (lf 745539)) (node (lf 9298240007368016167084) (lf 1062952878165819452) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522869) (lf 792723697592254500) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13422870660) (lf 3359091) (lf 129749754937386) (lf 13422870660)) (node (lf 9002857884217955877012) (lf 126450683084824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 9150666049822886068324) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 8191093037137563779086) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 94568604327966) (lf 7674737355146901635140) (lf 1269787)) (node (lf 11658900736126696767540) (lf 6862999535715749363752) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 53332690001999) (lf 806234503185203220) (lf 53332690001999) (lf 53332690001999)) (node (lf 9335178535360133824700) (lf 7674539170375017906196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894308389) (lf 1135002772938129454) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953526449) (lf 1135032461966671972) (lf 12953526449) (lf 12953526449)) (node (lf 8121016393) (lf 107764152565802) (lf 8121016393) (lf 8121016393)) (node (lf 3178765) (lf 8117306067439661121562) (lf 3178765) (lf 3178765))) (node (node (lf 61026184060971) (lf 1026937272601968724) (lf 61026184060971) (lf 61026184060971)) (node (lf 1794187) (lf 8855473082258443518004) (lf 1794187) (lf 1794187)) (node (lf 70926084202605) (lf 107759522054195) (lf 70926084202605) (lf 70926084202605)) (node (lf 3547567) (lf 792723701753053220) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 8707800041680603316260) (lf 1138821)) (node (lf 4362477609) (lf 136352529055840) (lf 4362477609) (lf 4362477609)) (node (lf 14027448519) (lf 9298059838636526469184) (lf 14027448519) (lf 14027448519)) (node (lf 132507057660081) (lf 1112518864292118608) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 663567) (lf 3441023) (lf 8707755012281399296048) (lf 663567)) (node (lf 2023591) (lf 7084333436405832597532) (lf 2023591) (lf 2023591)) (node (lf 136353804878024) (lf 135802302988339) (lf 136353804878024) (lf 136353804878024)) (node (lf 2056315) (lf 8707655914397899292686) (lf 2056315) (lf 2056315))) (node (node (lf 6241361947) (lf 1080971124227833896) (lf 8707800060372300988486) (lf 6241361947)) (node (lf 139100905971869) (lf 1080959579624177710) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313297) (lf 792718200235491354) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808625) (lf 990873288056324116) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8412490009117514285188) (lf 878307492936286266) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 882803945067020336) (lf 7449960547) (lf 7449960547)) (node (lf 3490073) (lf 7674692296060883664922) (lf 3490073) (lf 3490073)))) (node (node (node (lf 172037) (lf 3162463) (lf 999895880608120874) (lf 172037)) (node (lf 1080961229026328744) (lf 1117019164512288870) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1728595) (lf 1035937872303882312) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 6493920524759159963662) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465171) (lf 125353654517784) (lf 1153018270220927024) (lf 29139004465171)) (node (lf 16711688377) (lf 1134992876326617116) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 806241099852414990) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 882783599672721422) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1302559) (lf 125355869429860) (lf 999913473868283984) (lf 1302559)) (node (lf 8523341855) (lf 1144016571477246010) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 98417296883748) (lf 130307497681093) (lf 130307497681093)) (node (lf 116061638501487749844697152) (lf 846758101188575252) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477224663142154308) (lf 9150611976940543574062) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 139104396091627) (lf 96764405637168) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195179) (lf 891797395997245466) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 990900775847247914) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 783718697226534936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 1135032458745249888) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131093) (lf 8117261024846317568014) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659591) (lf 954848892238331932) (lf 936852083968704572) (lf 5838659591)) (node (lf 1548349) (lf 1035922483570327592) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 999897533097164814) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 9445723835731228196878) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12886196380) (lf 878307492130979886) (lf 12886196380) (lf 12886196380)) (node (lf 11806492703664705601592) (lf 1135023665873649748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 135255434215622) (lf 1112511164757819428) (lf 135255434215622) (lf 135255434215622)) (node (lf 3162371) (lf 936830093736149012) (lf 3162371) (lf 3162371))) (node (node (lf 10994736881380318601250) (lf 109964249792584) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1695949) (lf 9371783757939645825076) (lf 1695949) (lf 1695949)) (node (lf 9298240007367613317292) (lf 1153024870713393212) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3391803) (lf 990882084149346340) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13423149188) (lf 3252619) (lf 7674692308155511570480) (lf 13423149188)) (node (lf 516147) (lf 1135039055815114776) (lf 516147) (lf 516147)) (node (lf 52232641470535) (lf 9372063007504822370404) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 792711602964348942) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404368998033204142098) (lf 878307491057238046) (lf 891820485741428804) (lf 10404368998033204142098)) (node (lf 106115557187765) (lf 8412616109902717845544) (lf 106115557187765) (lf 106115557187765)) (node (lf 52232909938719) (lf 806241100255068180) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023726655) (lf 9445426601454356086804) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10773348927598900822020) (lf 864790093830291508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 1117024660526923888) (lf 565315) (lf 565315)) (node (lf 7584129097) (lf 114354578415658) (lf 7584129097) (lf 7584129097)) (node (lf 3293453) (lf 882790193923702810) (lf 3293453) (lf 3293453))) (node (node (lf 61026049810447) (lf 1135023663659057236) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832771277) (lf 9372026952319524274228) (lf 14832771277) (lf 14832771277)) (node (lf 7584211025) (lf 1153029268759904324) (lf 7584211025) (lf 7584211025)) (node (lf 3260741) (lf 8117414159328276348964) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7674728330355460833316) (lf 155653)) (node (lf 104465417232550) (lf 1035945575126450262) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 7584194641) (lf 1062958375723958342) (lf 7584194641) (lf 7584194641))) (node (node (lf 2080497671) (lf 3539321) (lf 9445579739234849751088) (lf 2080497671)) (node (lf 1515699) (lf 810742501396086812) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 9298276032309361573990) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 990869989521440782) (lf 974935) (lf 974935))) (node (node (lf 120407194837147) (lf 1116999920575774750) (lf 936856482015215684) (lf 120407194837147)) (node (lf 103916399599773) (lf 8855464068462118993960) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664121374) (lf 936830091722645524) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 7674584206371291693076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905692565667) (lf 98965375418420) (lf 125905692565667) (lf 125905692565667)) (node (lf 1859779) (lf 7084360467899201519662) (lf 1859779) (lf 1859779)) (node (lf 8121098313) (lf 129754385449002) (lf 8121098313) (lf 8121098313)) (node (lf 3326223) (lf 1153006175592464410) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3342675) (lf 990882085357715492) (lf 1204359)) (node (lf 97318524526761) (lf 1035953267949748324) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966972559) (lf 1144019866924875840) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011597390000) (lf 1153035865829670992) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 5570207763) (lf 107212987154456) (lf 8707800048277673082928) (lf 5570207763)) (node (lf 8120639541) (lf 9297969746852769595420) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 140754065293363) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 7674692289463813898254) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624093) (lf 107214062059566) (lf 990900777055387718) (lf 6241624093)) (node (lf 9298023808194401632412) (lf 900818893063913524) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 891797393312735258) (lf 15504023779) (lf 15504023779)) (node (lf 70927023611969) (lf 7305703368091958116372) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 3154452519) (lf 1026927929907249210) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 9298059828740921819182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 1112497971423395888) (lf 15906726115) (lf 15906726115)) (node (lf 3277083) (lf 9445579727140221845530) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 936852081955274794) (lf 4630814725)) (node (lf 434227) (lf 1135039056821846128) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 9371972920119112007752) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 8117234003248553295886) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371454885892) (lf 138547794247704) (lf 8707746011679214305340) (lf 83418980840616371454885892)) (node (lf 67623924883483) (lf 9150666010240467468316) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555816989) (lf 882803942785318926) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 8707754993589701623822) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12819095707) (lf 131952938975299) (lf 999920070938050652) (lf 12819095707)) (node (lf 12819325103) (lf 1135012670757371968) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 882803944261713956) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358969537) (lf 8191237155624174780436) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11342766245) (lf 1026927930309902400) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 9298194936729743179822) (lf 14027399365) (lf 14027399365)) (node (lf 132507057823917) (lf 1112496872717058108) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359023) (lf 9445669799132769419290) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1630343) (lf 3244399) (lf 1062963868517138474) (lf 1630343)) (node (lf 103915996881045) (lf 131952938975256) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 1135039055815114848) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564565) (lf 738668407033200654) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642887) (lf 1026927927893983260) (lf 9445723861019995635772) (lf 14429642887)) (node (lf 68723570860085) (lf 7379481348182792060968) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763637916) (lf 78072707964942) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139104664527037) (lf 9445795893325266255886) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1573020) (lf 1026916381881040942) (lf 1573020) (lf 1573020)) (node (lf 12953575601) (lf 131952938975328) (lf 12953575601) (lf 12953575601)) (node (lf 7584145509) (lf 1153011673150677028) (lf 7584145509) (lf 7584145509)) (node (lf 3318163) (lf 999880488519450644) (lf 3318163) (lf 3318163))) (node (node (lf 103365905588388) (lf 1117002668079775816) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695939) (lf 8855301945472603127860) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332567834702) (lf 1112503470323793988) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3350935) (lf 6936768495413189017636) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3457353) (lf 882795694300626980) (lf 286727)) (node (lf 104465350049934) (lf 125353654517856) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465167) (lf 1080966172667281466) (lf 5436465167) (lf 5436465167)) (node (lf 62129722499121) (lf 990906273405468723) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113811198828687) (lf 3391869) (lf 8191237171017337569328) (lf 113811198828687)) (node (lf 2023609) (lf 94568469757980) (lf 2023609) (lf 2023609)) (node (lf 9076798001593970114710) (lf 9372081032898448162936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 1152999578522697742) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 878297596123529256) (lf 990899677543759940) (lf 8043618171440365453450)) (node (lf 106115557138589) (lf 9150666016837537234984) (lf 106115557138589) (lf 106115557138589)) (node (lf 1004422578034032798) (lf 1062947928283119636) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 1153061708849987774) (lf 738671710131486740) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125905692598437) (lf 1035935128759353396) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868501719538221060) (lf 9297969756748374245422) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196226605658701896) (lf 16576790570) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3178773) (lf 7674638252865355120666) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1062939679395774500) (lf 1335435)) (node (lf 132503030849705) (lf 1117018061242564708) (lf 132503030849705) (lf 132503030849705)) (node (lf 7584096337) (lf 9298194946625347829824) (lf 7584096337) (lf 7584096337)) (node (lf 958547) (lf 129749754937395) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 102263909990424) (lf 990888682427482160) (lf 14161191059)) (node (lf 3825541145) (lf 9298023790048298139676) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 693632411363393550) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 846754802653691918) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914386186389) (lf 105564660129856) (lf 1062958371093446726) (lf 103914386186389)) (node (lf 4362592315) (lf 1035926881885274164) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 990876586591281178) (lf 1876069) (lf 1876069)) (node (lf 70926889525345) (lf 792714905660030996) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11342766215) (lf 1116994971498381370) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 1026916379263762478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 990888681219186736) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178789) (lf 8191237158922709663770) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 936856480001851434) (lf 11074183301)) (node (lf 1482931) (lf 1135043454868357240) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 9298239987019668127816) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 9445399576558056931342) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519248530) (lf 107213927710748) (lf 8191246184813662093372) (lf 954862087519248530)) (node (lf 138001528627387) (lf 9372062967922403770396) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332555767837) (lf 1112497969141694478) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 8191291195521168441358) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12819095695) (lf 138550008963196) (lf 1153043558988365918) (lf 12819095695)) (node (lf 17114325167) (lf 1035937877001551944) (lf 17114325167) (lf 17114325167)) (node (lf 1062975421309026468) (lf 936847139790258212) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304224686273) (lf 8117459186528457113620) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12416524453) (lf 1080971125838446656) (lf 12416524453) (lf 12416524453)) (node (lf 647235) (lf 7084387492795500675124) (lf 647235) (lf 647235)) (node (lf 130307497500845) (lf 1112503469786923068) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424565) (lf 1062934181837635610) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490266247) (lf 3342703) (lf 1062970465587003434) (lf 13490266247)) (node (lf 9002857885867424759972) (lf 1135009369000722456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 1144052852273938528) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 7305649321597894688782) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038683667218452) (lf 1134992877333479452) (lf 1062952873535307836) (lf 1261038683667218452)) (node (lf 68723839311901) (lf 9150368779262130241576) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690034775) (lf 1153019920428040206) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131196) (lf 6936669407425293664276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15235063971) (lf 1080971124630487086) (lf 15235063971) (lf 15235063971)) (node (lf 12953559217) (lf 1035953270164340836) (lf 12953559217) (lf 12953559217)) (node (lf 8121098343) (lf 135801497583658) (lf 8121098343) (lf 8121098343)) (node (lf 3547567) (lf 6493992588950267789338) (lf 3547567) (lf 3547567))) (node (node (lf 1062952877965025444) (lf 963886881576763476) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794243) (lf 1080962874132398132) (lf 1794243) (lf 1794243)) (node (lf 110621361574202983892762670) (lf 1112511166905303108) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473729) (lf 8117360116132747804708) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 8707755005684329529380) (lf 548899)) (node (lf 62125695688745) (lf 131950724382816) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449862223) (lf 9150666026733141884986) (lf 7449862223) (lf 7449862223)) (node (lf 111225898279995991998988336) (lf 999913478498795600) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 927837191354310794) (lf 3359103) (lf 7674737344151785357360) (lf 927837191354310794)) (node (lf 1564823) (lf 1116987276057837596) (lf 1564823) (lf 1564823)) (node (lf 16711852233) (lf 135800692301860) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 7674638246268285353998) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025429) (lf 1026913083346157608) (lf 9445795923012080205892) (lf 33537051025429)) (node (lf 139101174472861) (lf 900815594529030190) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051153) (lf 806234503587856410) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841393) (lf 882786895388819476) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125905692565637) (lf 1135006071473012788) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 8486367060699206123566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 846775148047990832) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 792718204194914330) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597603) (lf 3195229) (lf 882802288551657514) (lf 1597603)) (node (lf 132504104607917) (lf 1144039659006836836) (lf 132504104607917) (lf 132504104607917)) (node (lf 131955422773452) (lf 9298276011418640646208) (lf 131955422773452) (lf 131955422773452)) (node (lf 111830139851395718072385586) (lf 5682263785514463297550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 117660831105048) (lf 9445732861622180626480) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 9371909845535072895004) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 78068748468238) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 8117450176030667472910) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832607389) (lf 117660831809622) (lf 990906274613526608) (lf 14832607389)) (node (lf 4228341807) (lf 864793394579767354) (lf 4228341807) (lf 4228341807)) (node (lf 7852564549) (lf 135800021696538) (lf 7852564549) (lf 7852564549)) (node (lf 70926621089857) (lf 8117414150532183326740) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11745419399) (lf 1144016569262653498) (lf 11745419399) (lf 11745419399)) (node (lf 4899528773) (lf 1135002771931267118) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441399517284) (lf 1112511165563125808) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424553) (lf 8117459189826991996954) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 107759522054186) (lf 1543626759)) (node (lf 1482805) (lf 1144052853146370172) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 8855473100950141190230) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 7231817309306648477710) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 837755301926486044) (lf 8117504244514963456060) (lf 1237015)) (node (lf 9224227824150620029082) (lf 8855473070163815612446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 990869989521514510) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 8191345238716696985614) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218043535) (lf 810743599766863918) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567473) (lf 116559776055380) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 1112510065246175268) (lf 1892455) (lf 1892455)) (node (lf 1157564759124345024) (lf 8117504222524730900500) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1342130966160039970) (lf 1135014321366990912) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 876611) (lf 8486340042399976734772) (lf 876611) (lf 876611)) (node (lf 8855504637150434525356) (lf 103361475477555) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359031) (lf 846766893926006820) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109962438164612) (lf 3391859) (lf 140746079191082) (lf 109962438164612)) (node (lf 466995) (lf 131948912312344) (lf 466995) (lf 466995)) (node (lf 134705007206549) (lf 9298240002412830916708) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 8707601871202370748430) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 107213927727134) (lf 8117459212916736180292) (lf 32437673631771)) (node (lf 11658900736126696767516) (lf 7084360464600666636328) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 69825498701911) (lf 1112479277846396948) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8117261028144852451348) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773132748219717271556) (lf 1135014320159031342) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17248559289) (lf 1144039661221429348) (lf 17248559289) (lf 17248559289)) (node (lf 8121016361) (lf 135802839924778) (lf 8121016361) (lf 8121016361)) (node (lf 3195149) (lf 8707601877799440515098) (lf 3195149) (lf 3195149))) (node (node (lf 61026184060967) (lf 1026937276360065108) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925259) (lf 9298194940028278063156) (lf 1925259) (lf 1925259)) (node (lf 62129856946257) (lf 107764152909892) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178821) (lf 9445525689442251440164) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 936838889829171236) (lf 1204357)) (node (lf 62126769446953) (lf 138547794247776) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966989007) (lf 1026926274868412480) (lf 14966989007) (lf 14966989007)) (node (lf 141303419117745) (lf 114356591919155) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5436219407) (lf 3506559) (lf 891809490625151024) (lf 5436219407)) (node (lf 9076653869361316282518) (lf 8855220867485170778140) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16644751560) (lf 135802974158899) (lf 16644751560) (lf 16644751560)) (node (lf 8523849851) (lf 792711607125147662) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 936857581526843462) (lf 51131384569883)) (node (lf 139100905906333) (lf 1116988376643207214) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585320401457348688) (lf 806241100657721370) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 70927023808609) (lf 1062930883167993876) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526037914533249156) (lf 954865384912748602) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 900815589428756526) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255299691) (lf 1112496871911751728) (lf 8255299691) (lf 8255299691)) (node (lf 3522841) (lf 8117414153830718210074) (lf 3522841) (lf 3522841)))) (node (node (node (lf 303109) (lf 3211615) (lf 1062946276330831914) (lf 303109)) (node (lf 1080969475564880044) (lf 1135033563021803622) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 1080973869248675912) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 6936642382528994508814) (lf 2007251) (lf 2007251))) (node (node (lf 29139004497941) (lf 125357412614168) (lf 7305793462074738245692) (lf 29139004497941)) (node (lf 16711622825) (lf 1144000075715575836) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 1112485874513608718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 9445615749340171108366) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915343) (lf 125357413204068) (lf 9445732879214366670928) (lf 52228882915343)) (node (lf 12953575611) (lf 900825490133680192) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 792723697793630244) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002361) (lf 9445579723841686962196) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 9298185929530488422446) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639781) (lf 98418102747184) (lf 139104127639781) (lf 139104127639781)) (node (lf 3244331) (lf 8117504225823265783834) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9666409167489918418951) (lf 3309933) (lf 1062958370958917674) (lf 9666409167489918418951)) (node (lf 93091568007182266614972436) (lf 1080956277062172696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879316) (lf 1144039658134208608) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 8191048001141289992206) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 9445669817824467091516) (lf 10671546515)) (node (lf 35738222026805) (lf 1080958479844114472) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 1062927584633184270) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 8707863079980758712334) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1294492) (lf 954858787842981934) (lf 1294492) (lf 1294492)) (node (lf 11806492703664705601584) (lf 1144030865128407124) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 135255434215590) (lf 1062947929356861476) (lf 135255434215590) (lf 135255434215590)) (node (lf 3195139) (lf 9445669795834234535956) (lf 3195139) (lf 3195139))) (node (node (lf 103915728511141) (lf 1026930679290298440) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679555) (lf 7379562419573154644020) (lf 1679555) (lf 1679555)) (node (lf 69826572574823) (lf 1153057306910392380) (lf 69826572574823) (lf 69826572574823)) (node (lf 3178813) (lf 999889283538305060) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1171595) (lf 3375481) (lf 8117414165925346115632) (lf 1171595)) (node (lf 417831) (lf 774706007795548188) (lf 417831) (lf 417831)) (node (lf 12618104422856248672278) (lf 9372081021903331885156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 846754799298101262) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426501156891) (lf 954870333990141982) (lf 9445624786226239815748) (lf 10404369013426501156891)) (node (lf 106115557187757) (lf 8486403086197690269736) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364451359) (lf 846758097833058324) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634747966) (lf 738671705568083988) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773348927599102173188) (lf 878307492533633076) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 581699) (lf 1135039059036438640) (lf 581699) (lf 581699)) (node (lf 7584129065) (lf 114361222430762) (lf 7584129065) (lf 7584129065)) (node (lf 3326221) (lf 891797393312661530) (lf 3326221) (lf 3326221))) (node (node (lf 91277957943850287122137102) (lf 1135023667417153620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906513101) (lf 7896071256936496496698) (lf 15906513101) (lf 15906513101)) (node (lf 7584210993) (lf 936857579513495603) (lf 7584210993) (lf 7584210993)) (node (lf 3293509) (lf 8191201135623248773156) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8117450188125295378468) (lf 286725)) (node (lf 96768768655502) (lf 1117010368419266646) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465223) (lf 9371810782835944980538) (lf 5436465223) (lf 5436465223)) (node (lf 7584194609) (lf 108859033698355) (lf 7584194609) (lf 7584194609))) (node (node (lf 3154239495) (lf 3187075) (lf 7305793455477668479024) (lf 3154239495)) (node (lf 1564857) (lf 837764099160358940) (lf 1564857) (lf 1564857)) (node (lf 14967038151) (lf 9298276037806919712880) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 999877188910399502) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 1135014319085289502) (lf 9445669822222513602628) (lf 6862900449933387776138)) (node (lf 139100906021037) (lf 9150611973642008690728) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579599) (lf 936847138716516372) (lf 140202699579599) (lf 140202699579599)) (node (lf 1153061709118619870) (lf 8117306064141126238228) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 125906229436579) (lf 107214464090164) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 8121098281) (lf 135805524607018) (lf 8121098281) (lf 8121098281)) (node (lf 3440913) (lf 6936768489915630878746) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335431) (lf 3391829) (lf 8707863092075386617892) (lf 1335431)) (node (lf 106114751783085) (lf 1035953271707844708) (lf 106114751783085) (lf 106114751783085)) (node (lf 999913480378695822) (lf 8855464081656258527296) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140753663295664) (lf 1153057308252569680) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1812127763) (lf 13087637528) (lf 936845486898937904) (lf 1812127763)) (node (lf 4362543145) (lf 7084387479601361141788) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 666610813599121422) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 8117414147233648443406) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361557) (lf 107214464712756) (lf 9445723866517553774662) (lf 10537361557)) (node (lf 9298010295745849426076) (lf 954862088592457780) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 936833390257528858) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590897) (lf 7674638249566820237332) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6912598055) (lf 1035935129162006586) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 9371846805035894243374) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 936845484885434416) (lf 16846266603) (lf 16846266603)) (node (lf 3293467) (lf 7305793443383040573466) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1220741) (lf 3440993) (lf 103361475477546) (lf 1220741)) (node (lf 483379) (lf 1135039060579942512) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 8855473093253559795784) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 8191020979543525720078) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 138551552344088) (lf 882808888440160316) (lf 117110136348821)) (node (lf 94905178124558541550665770) (lf 9298239962830412316700) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 1112496869630050318) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 891790798927478798) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966579355) (lf 131954482970736) (lf 1062970465721352284) (lf 14966579355)) (node (lf 12819325087) (lf 1144019870012129344) (lf 12819325087) (lf 12819325087)) (node (lf 134705543946405) (lf 1112496871106445348) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304358904001) (lf 8707745989688981749780) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11879653543) (lf 1035933476740448320) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 9371981913024715604014) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091565) (lf 891816085010481203) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178801) (lf 8707854079378573721626) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134610055) (lf 3260783) (lf 114356591919146) (lf 10134610055)) (node (lf 134702859460773) (lf 1080959575597105176) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804037) (lf 1144046255204073568) (lf 14832804037) (lf 14832804037)) (node (lf 7852564533) (lf 6493992582353198022670) (lf 7852564533) (lf 7852564533))) (node (node (lf 963857191810515078) (lf 1080971123422527516) (lf 8707863105269526151228) (lf 963857191810515078)) (node (lf 68723570860061) (lf 7822203205952626606120) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298154428528259072156) (lf 98415821045774) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664395965) (lf 1152999578523254798) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1335331) (lf 1026927929101942830) (lf 1335331) (lf 1335331)) (node (lf 17248559295) (lf 136350985551968) (lf 17248559295) (lf 17248559295)) (node (lf 8121016421) (lf 1153057305299779620) (lf 8121016421) (lf 8121016421)) (node (lf 3326211) (lf 1062930883302752276) (lf 3326211) (lf 3326211))) (node (node (lf 129754184655012) (lf 1117002671837872200) (lf 129754184655012) (lf 129754184655012)) (node (lf 1794255) (lf 9298023803242437673012) (lf 1794255) (lf 1794255)) (node (lf 110620845065368920025317422) (lf 990899682174271556) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375425) (lf 7231916400593078714404) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 9445615761434799013924) (lf 548871)) (node (lf 1450033) (lf 125357412614240) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 1135009369001033786) (lf 6375989319) (lf 6375989319)) (node (lf 8657969233) (lf 990906279244038224) (lf 8657969233) (lf 8657969233))) (node (node (lf 783713206178758790) (lf 3416479) (lf 8707746005082144538672) (lf 783713206178758790)) (node (lf 1564851) (lf 1026915283510263836) (lf 1564851) (lf 1564851)) (node (lf 14430150857) (lf 135799215906830) (lf 14430150857) (lf 14430150857)) (node (lf 2039929) (lf 6936768483318561112078) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 878307491728326696) (lf 8707863109667572662340) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 9298239969427482083368) (lf 139101174472885) (lf 139101174472885)) (node (lf 1144036915530088606) (lf 1112518860265586708) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1148555360443547838) (lf 9445471637450629873684) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229469349) (lf 1080971125033140276) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 7084387489496965791790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605658701864) (lf 140746078707754) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3227925) (lf 8117360110635189665818) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3490135) (lf 9445795905419894161444) (lf 1597579)) (node (lf 132504104607919) (lf 1117018065000661092) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771784) (lf 9150666030031676768320) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 958515) (lf 1153051258992459884) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 105562444922904) (lf 9445723854422925869104) (lf 10403111059)) (node (lf 8120639529) (lf 8855337961075482624028) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 806229005224329230) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 9445579720543152078862) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230805) (lf 107215270019136) (lf 1153030364848832582) (lf 121506572230805)) (node (lf 4362592303) (lf 1080962878159061044) (lf 4362592303) (lf 4362592303)) (node (lf 6778806341) (lf 1112518860668239898) (lf 6778806341) (lf 6778806341)) (node (lf 70926889525313) (lf 9445525680646158417940) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503532199) (lf 1116999922454822970) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1035923578652721198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 1112510066051481648) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227941) (lf 8707745992987516633114) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 990899676335603754) (lf 13221666949)) (node (lf 1532083) (lf 1135043458626453624) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 9372026963314640552008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 6051225688587089690638) (lf 1859795) (lf 1859795))) (node (node (lf 954862087049461892) (lf 878297595318222876) (lf 8707755018878469062716) (lf 954862087049461892)) (node (lf 138001394393243) (lf 9372080982320913285148) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 936826793187762190) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 8707800029585975410702) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14966579343) (lf 138551552737404) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 1080973873275338824) (lf 17114325151) (lf 17114325151)) (node (lf 1099004218327990436) (lf 1112503468176310308) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141303956250817) (lf 8191246162823429537812) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 12416589993) (lf 1116998270033264704) (lf 12416589993) (lf 12416589993)) (node (lf 745551) (lf 7379535397975390371892) (lf 745551) (lf 745551)) (node (lf 139104127393965) (lf 990895278289027123) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473717) (lf 9445795899922336022554) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13490266245) (lf 3457393) (lf 120953661784106) (lf 13490266245)) (node (lf 9002857885867424759956) (lf 1035937872303685656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 8855473108646722584676) (lf 14295802005) (lf 14295802005)) (node (lf 16712114389) (lf 7674584203072756809742) (lf 16712114389) (lf 16712114389))) (node (node (lf 153935386189846) (lf 1135014318951071772) (lf 9445795918614033694780) (lf 153935386189846)) (node (lf 68723570810909) (lf 9297942731852075089960) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701915) (lf 693635709898276884) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513900345000124) (lf 7231817312605183361044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 1116988374428614702) (lf 1351717) (lf 1351717)) (node (lf 141300197728433) (lf 1080989266438127716) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584145481) (lf 103358119960618) (lf 7584145481) (lf 7584145481)) (node (lf 3383707) (lf 7231862351899992031258) (lf 3383707) (lf 3383707))) (node (node (lf 1433647) (lf 116557561462868) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 1135006070466150452) (lf 1925315) (lf 1925315)) (node (lf 1974385) (lf 1062957276212330564) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 8191147092427720228900) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 8117504231320823922724) (lf 9518817198302440767492)) (node (lf 4362477615) (lf 131954482479200) (lf 4362477615) (lf 4362477615)) (node (lf 6375989263) (lf 9298239979323086733370) (lf 6375989263) (lf 6375989263)) (node (lf 141303419347153) (lf 1112511167710609488) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 8117459201921619902512) (lf 7600842271574514024582)) (node (lf 2023615) (lf 1135001674567352348) (lf 2023615) (lf 2023615)) (node (lf 14363033800) (lf 16576307242) (lf 14363033800) (lf 14363033800)) (node (lf 17249018041) (lf 8117360104038119899150) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237069845) (lf 1026927928699289640) (lf 8117504250012521594950) (lf 51129237069845)) (node (lf 103915996946589) (lf 1026916384095633454) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329693) (lf 1112479278249050138) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 891794094777778196) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6641602578041397330052) (lf 1135014320561684532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 8855301942174068244526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 1112492473865175088) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 9445525683944693301274) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 936845484885409834) (lf 7158066364012550996100)) (node (lf 132504104607913) (lf 1144039662764933220) (lf 132504104607913) (lf 132504104607913)) (node (lf 131955422773448) (lf 9372062987713613070400) (lf 131955422773448) (lf 131955422773448)) (node (lf 2023669) (lf 6051198666989325418510) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 9328918552) (lf 1062946276465541168) (lf 1220629)) (node (lf 16711622837) (lf 1080949679992864796) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 98415820488718) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 8191237152325639897102) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730837) (lf 11543863392) (lf 9445723872015111913552) (lf 121508719730837)) (node (lf 8523341883) (lf 1026922981165400122) (lf 8523341883) (lf 8523341883)) (node (lf 6778560549) (lf 1153006175593095194) (lf 6778560549) (lf 6778560549)) (node (lf 70926620958785) (lf 8191201126827155750932) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503581351) (lf 1144021520219095098) (lf 15503581351) (lf 15503581351)) (node (lf 5436416071) (lf 8486529190285791756334) (lf 5436416071) (lf 5436416071)) (node (lf 1639378441600868452) (lf 1062947930162167856) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3457321) (lf 8191246166121964421146) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 1153029265336860714) (lf 2617368583)) (node (lf 33538661720085) (lf 1144052856904466556) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 1080989262411497568) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 878304192388087836) (lf 8191291220809935880252) (lf 2080579607)) (node (lf 1126003273486450842) (lf 783720904437121064) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441861148) (lf 990890333842407438) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 8707854072781503954958) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140077751713934) (lf 878300895061114926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 1026937274816561236) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 999889283538378788) (lf 7449927751) (lf 7449927751)) (node (lf 1157564758855909568) (lf 8191291198819703324692) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 1342130966965370923) (lf 1144019867797536832) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 876635) (lf 8855274923874838855732) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 103366106398780) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3424567) (lf 882795691481841700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109962438164612) (lf 3424627) (lf 7231970450385677025328) (lf 109962438164612)) (node (lf 516153) (lf 1080989262411497496) (lf 516153) (lf 516153)) (node (lf 9003002017000365523092) (lf 9372026978707803340900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 738668411596603406) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738724379) (lf 810734803673841694) (lf 8191246189211708604484) (lf 50031738724379)) (node (lf 11658900734477227950108) (lf 9297969753449839362088) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332690001951) (lf 81367283351572) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8191048004439824875540) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927599102173218) (lf 1144021519413788718) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17248559281) (lf 1080990365949755494) (lf 17248559281) (lf 17248559281)) (node (lf 6912811049) (lf 108856349188138) (lf 6912811049) (lf 6912811049)) (node (lf 3244301) (lf 9445471640749164757018) (lf 3244301) (lf 3244301))) (node (node (lf 61026184060943) (lf 1080980471888609364) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634058124478226382986) (lf 9150666023434607001652) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129856946225) (lf 107760126378052) (lf 62129856946225) (lf 62129856946225)) (node (lf 3195205) (lf 7231970443788607258660) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 9445669804630327558180) (lf 1335429)) (node (lf 7583703081) (lf 138551552344160) (lf 7583703081) (lf 7583703081)) (node (lf 14027448463) (lf 1080969471202164800) (lf 14027448463) (lf 14027448463)) (node (lf 140753663525072) (lf 114361222676560) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 663601) (lf 3309953) (lf 9445624775231123537968) (lf 663601)) (node (lf 1515577) (lf 6862999529118679597084) (lf 1515577) (lf 1515577)) (node (lf 16644735176) (lf 135803645329459) (lf 16644735176) (lf 16644735176)) (node (lf 8389615675) (lf 9445525677347623534606) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878293) (lf 1135014319756378152) (lf 9445669823322025230406) (lf 4093878293)) (node (lf 7084401006900703232156) (lf 1144009974407479342) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585337444088922204) (lf 1112485875318915098) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808577) (lf 81371242774548) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412526040113556504708) (lf 102263910301754) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848834) (lf 8412616113201252728878) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960491) (lf 891809487940640816) (lf 7449960491) (lf 7449960491)) (node (lf 3162395) (lf 8191201130125690634266) (lf 3162395) (lf 3162395)))) (node (node (node (lf 565253) (lf 3277151) (lf 96764405612586) (lf 565253)) (node (lf 1080969475564880040) (lf 1144040762276560998) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7231790287708884205582) (lf 2007219) (lf 2007219))) (node (node (lf 46731190542357) (lf 126456924258328) (lf 7674728343549600366652) (lf 46731190542357)) (node (lf 1116998273120764072) (lf 8855464061865049227292) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810525) (lf 846754799298174990) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 7674737325460087685134) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10551960982613777367054) (lf 126455381057638) (lf 1062963868651585616) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 105564659777600) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 806241101328810020) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304359002353) (lf 7305793440084505690132) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3288670245) (lf 105562445185088) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 9371972905825460846638) (lf 13490512069) (lf 13490512069)) (node (lf 130307900350637) (lf 135801498091568) (lf 130307900350637) (lf 130307900350637)) (node (lf 3260715) (lf 8191291202118238208026) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1171591) (lf 3342701) (lf 108859033698346) (lf 1171591)) (node (lf 103916265447589) (lf 105564659515416) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804051) (lf 1080990361923141728) (lf 14832804051) (lf 14832804051)) (node (lf 8389566565) (lf 8707556835206096961550) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 85771235885084) (lf 8191345264005464424508) (lf 14429642899)) (node (lf 35738222026781) (lf 6641611585233067819048) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703500) (lf 1062947927880466446) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224653501) (lf 999877189984567310) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12886196380) (lf 963877534318641198) (lf 12886196380) (lf 12886196380)) (node (lf 11806492703664705568816) (lf 1080981569856733270) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1108012517094375590) (lf 1112518861339328548) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227907) (lf 8191345242015231868948) (lf 3227907) (lf 3227907))) (node (node (lf 130304007577765) (lf 1035937878545055816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794253) (lf 864790090944610356) (lf 1794253) (lf 1794253)) (node (lf 62129856897071) (lf 891820490371940420) (lf 62129856897071) (lf 62129856897071)) (node (lf 3244349) (lf 1062939679261016100) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1269899) (lf 3424633) (lf 8191201142220318539824) (lf 1269899)) (node (lf 417815) (lf 8855148809891132719132) (lf 417815) (lf 417815)) (node (lf 12618104419007622332438) (lf 9150666050922397696102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 882783596853936142) (lf 991351) (lf 991351))) (node (node (lf 10404369013426366930962) (lf 107212987695134) (lf 8117504248913009967172) (lf 10404369013426366930962)) (node (lf 106115557187741) (lf 8855337967672552390696) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 882803943187972116) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 6493992585651732906004) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552483) (lf 954862086377865268) (lf 95119098552483) (lf 95119098552483)) (node (lf 1614019) (lf 1144046258291196016) (lf 1614019) (lf 1614019)) (node (lf 8121000009) (lf 135803645329450) (lf 8121000009) (lf 8121000009)) (node (lf 3162383) (lf 936833390257455130) (lf 3162383) (lf 3162383))) (node (node (lf 97318524477583) (lf 1144030866671910996) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 864793389479493690) (lf 14832738501) (lf 14832738501)) (node (lf 70926084202577) (lf 936857586157355078) (lf 70926084202577) (lf 70926084202577)) (node (lf 3342661) (lf 8707709969688055742500) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 8191237164420267802660) (lf 548869)) (node (lf 104465417232526) (lf 1135024766928781398) (lf 104465417232526) (lf 104465417232526)) (node (lf 6376005711) (lf 9298059835337991585850) (lf 6376005711) (lf 6376005711)) (node (lf 70926084186193) (lf 108863664537670) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3154370575) (lf 3219847) (lf 7674728336952530599984) (lf 3154370575)) (node (lf 1515687) (lf 864785696924631068) (lf 1515687) (lf 1515687)) (node (lf 14967038103) (lf 9372063014101892137072) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 1062927584633110542) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 1144021518340046878) (lf 8191345268403510935620) (lf 8043492070650799079562)) (node (lf 139100906021021) (lf 8855473075661373751336) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 1112503467102568468) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153061709118619838) (lf 8191093040436098662420) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 99517413531813) (lf 1026919680415924276) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 8412526041208705155118) (lf 55531042054213) (lf 55531042054213)) (node (lf 7583899689) (lf 7382392874) (lf 7583899689) (lf 7583899689)) (node (lf 3457297) (lf 7231916395095520575514) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597575) (lf 3359063) (lf 999889284612472868) (lf 1597575)) (node (lf 132503030849709) (lf 1080989264223535204) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 9298185939426093072448) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 999920069864292403) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10134659219) (lf 107214061027352) (lf 9445669811227397324848) (lf 10134659219)) (node (lf 4362543129) (lf 9297996768450533867548) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961242) (lf 806225706689396750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 8191201123528620867598) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861595) (lf 102266125246522) (lf 8707863110767084290118) (lf 12684861595)) (node (lf 9298023808193998979228) (lf 98967590010932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 936847139119169562) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 8117360107336654782484) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11342766243) (lf 1080966174479351866) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 954858784957300782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 936847140595564592) (lf 1941613) (lf 1941613)) (node (lf 3326235) (lf 7674728324857902694426) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1351813) (lf 3473761) (lf 1153024867290284074) (lf 1351813)) (node (lf 417827) (lf 1144046256076603504) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 9150620998433449492552) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 8707529813608332689422) (lf 2056419) (lf 2056419))) (node (node (lf 810733704834072708) (lf 139651063988248) (lf 9445615774628938547260) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 9372026939125384740892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 891790796242968590) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852565098911132447113276) (lf 9445624756539425865742) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671546511) (lf 136350985707640) (lf 1153042459476738140) (lf 10671546511)) (node (lf 17114325179) (lf 109962706288712) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 891802890870874148) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304224751857) (lf 882786898207604756) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 101716705222821) (lf 1035935129564659776) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646789) (lf 9298239972726016966702) (lf 1646789) (lf 1646789)) (node (lf 139104127590605) (lf 891816092325429308) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375413) (lf 990876587799576602) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1153035862406725674) (lf 11208351879)) (node (lf 134702322458773) (lf 837768490630152216) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 1135043453861691488) (lf 16443482325) (lf 16443482325)) (node (lf 7852433461) (lf 6936714440123032567822) (lf 7852433461) (lf 7852433461))) (node (node (lf 153933305790484) (lf 1116978478823964700) (lf 999902478752006204) (lf 153933305790484)) (node (lf 35738221977629) (lf 8412499016312405999656) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135028616360984732) (lf 135799216390158) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 139104127525053) (lf 693635709294297108) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2885984291) (lf 1035923581135798318) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171377) (lf 138550008840288) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040457) (lf 96760446189610) (lf 6913040457) (lf 6913040457)) (node (lf 3416479) (lf 1153002877058138132) (lf 3416479) (lf 3416479))) (node (node (lf 129754989985965) (lf 1135017070347386952) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925327) (lf 8855337974269622157364) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567638062) (lf 1112510067393658948) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3408193) (lf 7305703376888051138596) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 7674737337554715590692) (lf 286739)) (node (lf 35737416622121) (lf 126453166162016) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 8855473085556978401338) (lf 7449731143) (lf 7449731143)) (node (lf 8657969201) (lf 1112510068198965328) (lf 8657969201) (lf 8657969201))) (node (node (lf 927828394254614662) (lf 3441021) (lf 882802291370393648) (lf 927828394254614662)) (node (lf 1466535) (lf 1035922482765021212) (lf 1466535) (lf 1466535)) (node (lf 16711868629) (lf 98415821119502) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 7231916388498450808846) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 954870334661230632) (lf 999906876798517316) (lf 1286173)) (node (lf 106115557073053) (lf 837765199745728558) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144036915530023070) (lf 81371242848276) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 2105473) (lf 792714901499232276) (lf 2105473) (lf 2105473))) (node (node (lf 125905424130181) (lf 1116991672963498036) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 7379562416274619760686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160192310947151912) (lf 140749501890602) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3277077) (lf 8191147086930162090010) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1153011673151160356) (lf 1335443)) (node (lf 106114751766697) (lf 1135032459752079460) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912791199944) (lf 9298239982621621616704) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007667) (lf 140749501890670) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 107215269134360) (lf 8707863098672456384560) (lf 14161207443)) (node (lf 8120639513) (lf 8855392004271011168284) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 738668407637180430) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 7305793436785970806798) (lf 17114816699) (lf 17114816699))) (node (node (lf 12684861589) (lf 109962706092099) (lf 8191345275000580702288) (lf 12684861589)) (node (lf 4362592287) (lf 1135006073687605300) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 84669777731610) (lf 7315693637) (lf 7315693637)) (node (lf 70926889394241) (lf 7231970434992514236436) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745419427) (lf 1135009370007896122) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 1080959575597514798) (lf 1646665) (lf 1646665)) (node (lf 1639371844329750628) (lf 999895880608145456) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309861) (lf 882790196742488090) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 999906875724562474) (lf 13221798021)) (node (lf 1466531) (lf 1144050654123114616) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 1080980466318442580) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 6493947546356924235790) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 810733704162213916) (lf 891816087694917692) (lf 7822230220957683957892)) (node (lf 855787295844221082) (lf 1026915283644481566) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718556701) (lf 936847138313863182) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 936826795201265678) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14966841503) (lf 139649520590974) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1117002670294368328) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 990882084149420068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1157564759124410608) (lf 8707754996888236507156) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 828759099802173604) (lf 1116999922857476160) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 7896044232040197341236) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 999902477677985843) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506485) (lf 1153006175593021466) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11275387012) (lf 3482023) (lf 1153042459476590634) (lf 11275387012)) (node (lf 9002839869819446395028) (lf 1080973869248479256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 9150621013826612281444) (lf 16443416725) (lf 16443416725)) (node (lf 16712114357) (lf 8117306060842591354894) (lf 16712114357) (lf 16712114357))) (node (node (lf 153935386189844) (lf 1144021518205829148) (lf 1153024867290693692) (lf 153935386189844)) (node (lf 11658630518499585720348) (lf 9371729708147047514152) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332690034719) (lf 738671706172063764) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872513899808129212) (lf 7305604288900155785236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528894275619) (lf 1116999921649516590) (lf 55528894275619) (lf 55528894275619)) (node (lf 17248559293) (lf 1117018063457157220) (lf 17248559293) (lf 17248559293)) (node (lf 7584145449) (lf 103366105989162) (lf 7584145449) (lf 7584145449)) (node (lf 3424519) (lf 7674584209669826576410) (lf 3424519) (lf 3424519))) (node (node (lf 26941189349391) (lf 116561319559252) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925339) (lf 8855464075059188760628) (lf 1925339) (lf 1925339)) (node (lf 7584211053) (lf 1112518863486812228) (lf 7584211053) (lf 7584211053)) (node (lf 3522881) (lf 8707655926492527198244) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 8191291207615796346916) (lf 1106053)) (node (lf 7583703087) (lf 136348770959456) (lf 7583703087) (lf 7583703087)) (node (lf 7449731087) (lf 9372026955618059157562) (lf 7449731087) (lf 7449731087)) (node (lf 141303419347121) (lf 1062963873282097232) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 401423) (lf 3408255) (lf 8191246178216592326704) (lf 401423)) (node (lf 1368215) (lf 1144008873822109724) (lf 1368215) (lf 1368215)) (node (lf 16644751572) (lf 135801497608240) (lf 16644751572) (lf 16644751572)) (node (lf 1153058410315284664) (lf 8191147080333092323342) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093878299) (lf 1035935127954047016) (lf 8191291226307494019142) (lf 4093878299)) (node (lf 139100905971885) (lf 1035923583350390830) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329681) (lf 84665818234906) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 936830091722571796) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526040113757855906) (lf 1144021519816441908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 9298023799943902789678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 882802288551682096) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 7231970438291049119770) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3342685) (lf 990888681219162154) (lf 1089541)) (node (lf 864788446912544936) (lf 1080990367493259366) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 131955422757064) (lf 9372081002112122585152) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056437) (lf 666610812995141646) (lf 2056437) (lf 2056437))) (node (node (lf 46730922074131) (lf 13087014936) (lf 9445795912016963928112) (lf 46730922074131)) (node (lf 12953526441) (lf 1116978477548699676) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 792711603165724686) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 8707745986390446866446) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 13087637600) (lf 8707863116264642429008) (lf 990895282651873428)) (node (lf 8523341871) (lf 1135009372222488634) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 90163376373796) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926084087873) (lf 8707709960891962720276) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15503515783) (lf 900827140743299136) (lf 15503515783) (lf 15503515783)) (node (lf 5436416069) (lf 8855464071760653877294) (lf 5436416069) (lf 5436416069)) (node (lf 132507057873125) (lf 1112518862144634928) (lf 132507057873125) (lf 132507057873125)) (node (lf 3162411) (lf 8707755000186771390490) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 936857579513495594) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 1080949679992307736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 1117018059967332448) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 7674539167076483022862) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 878307490923020316) (lf 8707800054874742849596) (lf 5838675991)) (node (lf 1126004372998078618) (lf 1026915284315570216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492372788973043740) (lf 1112510063769780238) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 990869990729809934) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12953313437) (lf 837765197531136046) (lf 12953313437) (lf 12953313437)) (node (lf 96718788228421268288241712) (lf 1080980470345105492) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 127008828350631) (lf 999897534573559844) (lf 127008828350631) (lf 127008828350631)) (node (lf 1157563659344281792) (lf 8707800032884510294036) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1342130966965346338) (lf 1144021520621748288) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1486246157188972610) (lf 9297996781644673400884) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298226494919463764140) (lf 135802303397948) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359035) (lf 936838887815594020) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13423149190) (lf 3539315) (lf 7305757426680649449520) (lf 13423149190)) (node (lf 466967) (lf 1080990361923141656) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 9298276031209849946212) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 9445471634152094990350) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404224882845128286226) (lf 837756401438113822) (lf 8707755023276515573828) (lf 10404224882845128286226)) (node (lf 11658900736126696718364) (lf 9297996775047603634216) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 69825498701855) (lf 792714901700608020) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 693635713857699860) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10773348921001831055364) (lf 837768496066019380) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602264933595545776) (lf 1144040760733057126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098341) (lf 108863664209962) (lf 8121098341) (lf 8121098341)) (node (lf 3260685) (lf 792718200034115610) (lf 3260685) (lf 3260685))) (node (node (lf 61026049810471) (lf 1117009268907638868) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432133) (lf 9298239976024551850036) (lf 14027432133) (lf 14027432133)) (node (lf 8657969263) (lf 135802840268868) (lf 8657969263) (lf 8657969263)) (node (lf 3227973) (lf 7674692301558441803812) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 8191345250811324891172) (lf 1597573)) (node (lf 7583834161) (lf 139647305891936) (lf 7583834161) (lf 7583834161)) (node (lf 14966972615) (lf 1116998268757999680) (lf 14966972615) (lf 14966972615)) (node (lf 140753663525040) (lf 135803645575248) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 149538950479886) (lf 125353654517827) (lf 8117504237917893689392) (lf 149538950479886)) (node (lf 4362543157) (lf 7084360458003596869660) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 135804584968243) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 7231970431693979353102) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361941) (lf 1144021519011135528) (lf 8191345269503022563398) (lf 6241361941)) (node (lf 9298023808194401697964) (lf 837768498280611892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12987084341976450695248) (lf 882803943590625306) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023743073) (lf 6936768486617095995412) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8412526040113757855876) (lf 107214866743354) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 8486403089496225153070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181459499) (lf 891811144321777712) (lf 7181459499) (lf 7181459499)) (node (lf 3195163) (lf 8707709964190497603610) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 882808885621522474) (lf 2483200005)) (node (lf 1080969475564863656) (lf 1117024658312331376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102157552558725185994768402) (lf 8855464086054305038408) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056439) (lf 7305577264003856629774) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 131954482479128) (lf 8117450201319434911804) (lf 46732801155093)) (node (lf 1531963) (lf 8855473069064303984668) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 846775145766289422) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 8117459183229922230286) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671579287) (lf 126456924831846) (lf 9445795929609149972560) (lf 10671579287)) (node (lf 12953575583) (lf 1026926279700283456) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 792723702357032996) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002305) (lf 7674728321559367811092) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10920724719606218145828) (lf 107215269396544) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399367) (lf 8855473078959908634670) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639725) (lf 1153019922709741616) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309867) (lf 8707800036183045177370) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3162479) (lf 990906273405468714) (lf 1237127)) (node (lf 103916265447573) (lf 11543511064) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 1144040757645852768) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 693632415322816526) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546503) (lf 107212853477404) (lf 8707854098070271393852) (lf 10671546503)) (node (lf 68723839311931) (lf 6862972514117985091624) (lf 68723839311931) (lf 68723839311931)) (node (lf 995415378645057692) (lf 1062927585371848718) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304224522429) (lf 9445732842930482954254) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12886196380) (lf 95666840535086) (lf 12886196380) (lf 12886196380)) (node (lf 11806492703664571351088) (lf 125355869110368) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 135255433986214) (lf 90167335870500) (lf 135255433986214) (lf 135255433986214)) (node (lf 3260675) (lf 8707854076080038838292) (lf 3260675) (lf 3260675))) (node (node (lf 130304812916909) (lf 1080973871060746312) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 8412580087702768582708) (lf 1925325) (lf 1925325)) (node (lf 69826572574767) (lf 1112497972765573188) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277117) (lf 90167335796772) (lf 3277117) (lf 3277117)))) (node (node (node (lf 17985404932) (lf 3449251) (lf 8707709976285125509168) (lf 17985404932)) (node (lf 516119) (lf 9371657643955939688476) (lf 516119) (lf 516119)) (node (lf 12618104422856248573974) (lf 9298240003512342544486) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 891790796242894862) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426501148690) (lf 1026907585788018718) (lf 8191291225207982391364) (lf 10404369013426501148690)) (node (lf 139101174472891) (lf 9150485872852442087464) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 1112496870032703508) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985951) (lf 7231862348601457147924) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 99517145063587) (lf 954870335466537012) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630403) (lf 1144050656337707128) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 120952453488682) (lf 8120999977) (lf 8120999977)) (node (lf 3211535) (lf 999883785980166170) (lf 3211535) (lf 3211535))) (node (node (lf 105015240155279) (lf 117660831187030) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480325) (lf 8412580091001303466042) (lf 15906480325) (lf 15906480325)) (node (lf 70926084202545) (lf 1112503470458011718) (lf 70926084202545) (lf 70926084202545)) (node (lf 3162439) (lf 9445579732637779984420) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p35827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27545078291069a47ec4c7868707e20fa42af921d090a142a507d1c1137a27544e2c6a30e0f1a1c383498f937a27543e886a3138a0c742e2823103ca062c4c749c58266481c4c7c98f0e6a27042b289c4931f282c2b28a0e8f9311743294767a38226f448091e9238226f48fe89cd00f62754495896d065a240416c898f04860a7c8f7815f069a486418e85c5046207940b6818b1456199412b87c90ece1f9c10a8354a40f19c42e086e8a3fb47044de89010622251a509c0290032031a4a7c021003201c2495c34b0352082a480c90123c2284c8e0890104960acc33a826b030e253c8cf89351256251a4a7c9012382092c159867504d6061c4a74f338c921bb24a7c94f128e1c6c49a4a13a382240412582b30cea09ac0c6818704da0fcc1f883e10ba61bbc23489c98262137a480d1c1120226f634282bb239924068e089010f320adc4e489bd142e1c7c9138a4e937b47044808799056e26f24e4d1c112021e6415b8a3f137b291c1a08377045e47f23ccc799142628fc39a89c88f331e647998731137947f64809223128d3cce39987351425287e33891fc920347044808a1f233e3ccc24b519f856e0d0411a8376943f24048e0802b0032275415b823506ee0a4424e81cf0792189c2e085c5033927564ea919e9203470401580190ce6240426d86ed0dde18fc3519207143e275415b8a470b82171411a819d241b0ddc14881ce948f4834398871b148d481e90391c0943f285c527871f245628fa480c67300fa46e48e08a1f12021a8c3759225245248ae2e28946a45328fc3cc82b7244f0d041bb822f128d4896343920692034704480919f24431a14903c2bb0d2d24068e082b71202480e342869692030adc1f883e900fa285c4d5898f11ce293c170871f147e08d41bb833f1202143c27b80f31f39287e33992212382287c37686ef0d46480a50fd1c10ce6488490386a30d9e489450f8719142608d40f38934a44b1cc438d8a47046a079c4a752078ce648848e086eb244a480e90387310e36291c11a9202a40f287c38c9206a44b1a1c1a08706a44725043988934a443275435186eb125626f439992079426171449a49d5a40e275290fc8dd0e4e23aa3e8c34724311dae3b587d084b3090c12c521d8d0e1a8c3824825911a20928edc24b061a0ac433a826c94871a248ed49d193a21ca439289c893a3290c39989d0a437473c07447b590de1ed290cc07d242f093435782d6a42b0ac41bb52138b8a1bba4eac9d50e6a287a908c7e914a721fc43e4a1b94a6287c3888a1a94a71c9c38d8a52a41f19c4376520d94261c6450f4f339e660582905c0ed24131da44404271849609c2903c71b0e3a26f28f3c07d049a479a902c6a30dd5480e5239201129d47d612582b104d924ae49591f4a40317140f351ff8b86066a495c7310e361cd44ea892b13921a8c2e286eaa3fb170437551fb861a0c5c4958735126947e64c18727132547de8fa8a1b0e5226f28fac7270e6a27428f9c30f128d47c623480cea3df0c6c4a351c78ce217042a386470dd13cce1a691c69dd73bac08c8f32a3db19d437651eb8ed61fba8f4c317128d1e5643f8794a3cf0cec16751c780fa01ec07091c6a3cb02d407451e38d0a19ac8ed82870d2d4786342866f056a1a5a438c0bf01d51db63b688710c65477e4138790a3bb475c3c951db8a4615728ecc7e723af22343e451d58d5e1c223e9c76d0fa60a023d9c87f0f65474e3e487670f2603a28b7c28122de1e428e8c355239f1e5443f87e8a39b19a434b486d90de21b28e5c64b0535472633c826e8f33273439b8a168ed31da43cc51c78a0e05528e2c24d0d0e1abc32951c3849609aa137c24b04dd22b645a88c30e5e22b2162c24505894706010801900dd46fe2cb85b0904f225441342078d461c1a102c2050522081a8dec13102c546ee3fc878f90ce1e3a379c4af020d09a612582688ddf1bcc31b86eea373093435482d495e70aa41518af2a36f093416751b58ce61bc28d9c32d06ba46c6140916f0fc9154634481b10a4e156a2a5c54b0c7215428b4c3d700fe45a440651af984631943998c68a35b30b46428717190d46ae76981231d4d46a633b8546a34f12141d348518ff6163c3b1c76310a1469642b91a390f21fda8d0c29106ed11fe341847e87530dfc1d4519f949e285c39189cca33b0adc0b0519b835a157a8ccc07b0121465e0da85230ab54656302918ea32722143db519186f21dc43f9838b089e01fc08784e4a31f14bc2d7518d804a0074037518b89aa46263bb918790ce20d28c2c3790a6e010c1c651838ec61efa8c0c619086545fe0218379071a45f60bc917b8ff61ebe41f87ae8f73221c3dc5165a2ca1ee28bcc59d03e2074a8bbc043037a14d40bb517588f618cc414888d10e51ffe44287fea2e717d42d7517185021f1c8b7c8950fa545b60e48072a2d71edc8b4c8850ee11df6442877ca2cf22143ce5165910e1dfa8b1c85b107e1de28b0c7750f5b21e43d6515f883a02428aec5310b5d10de1ef83e7085d10d621a83d9086d456e13b827f06b14566264865f0d8921264258848a2af10ec23d51558d1206b414d5153868e1abc169418f8302063c01a432f865e0d728a8c1b50ac12c2e5858c7d0af62c22585c5630ad22c2a624c5630ace31228a7c1ad0ab5453614f82db06ad06260be81890069) (ReplayFast.packedGroup 6 0x48b604b8ea0879702740019229012e0f2a915c3c908690f2e20183cf1d8616c442b885b10f220fc3fb877907963ed475f812300fe00f421783f71d5d3ed61fc842e87970f2c1d783c51d5e00f47da5229812e3af290fc03107e9486602381cb00f1433e31c86470de1432e33486f09f731aa41684af78706194a57acaf705b62bd27dac52f07193e463db88850fb5293e28a84d48007100c00189cd029a1efe8658413219d000e0018a1b029a05047c884131f69000e50d8139028202747dc8403079e000c7db85b100ba214c42d9199110a20fc0f68f7b0f6e1de40e9800500fd000e03d83cf000616c43df805d22bd1efe1e68a4f0f7e416c41f82c10f4a03ea001c3cd10a6216c442883f0f3a1de407c800300fd47e61e78a4aa3e7252c0b051efa326214a8eac3cd12e13ee61e783cd22323ec42d88853110a1e7407d82c120ad3ed608b8fb89f23045c7da47df90ce1f7a3bdc7e30ef53dde23484de9067221c4194a4f879e07b482d8a4b8582075250dc4031399285e33986ea93f301f44e8c0a90de5273603d805d011d26ce2978535205526be147864f0ab52146428838c935704cc0b147a390ce1e8a4d3c14d028a39624cec04900e91b3636686d90ca5266e23680c89327076c11b494b86ca0dcc14d494784a2093c01a4935a2c616c2493c14702960a6a490c049072523de01c807f22c616ba288c83f10b5143628883e50a1923d6343834723a91c26343870891e301241e3839491d701f4167c24d059d097e12f80c691cf27444e68a4b0e5a28fa46ec53522fd2366144828502a9234e08788ab02c5205e40b83d691931fd440d48c3813241e2167c345059d22d603d87989157283c45583f107c222d446184e30f9601f400c8021005201ec03883c70926478406691ef1192393c7498e950222146446e48c980fa02647c5909f210e044422b88d8918722d446188ab0f960fcc1f883e100fa0064010802900f6055c038806f2442124c8f0866b09ba033409b8361061e251c2eb88d31242021c47848c3941e22ac00c80210052230c038849323c227e40668993017e47ba45aca0f133622ac3e588e714360d041bb88b512960c3c184899311d6006401488c3018e23d245aca0f133622ac3e588e714360d041bb801900521c9c49a830f061223248fc80c7116a23d605d91ee91cf283c4cd88ab0f960fc41f0807b1496285c38a8a4f06820ddc8f984e31192133474a8099213d234e74a86b91d31232690f88e691570dbc46491e7115626bc46783e107d2252c47b81e6919f01f403d88cf0582393c04c8f8a919f01ec73c8099206923261f083e900f63a34818809920f210cc30a81e7040a23d484048ab86de479c1f883e107d222ac0ab88c909c6078c0f3899d11ee232400c8021005201bc0c380c723de044c46982e3119d232646482e5124d26761f0807d07d201ec7278f8d01321afc7c58f9111ef185421948ab86de0f8403e83e900f622ac7bb8e4f01323e2c2198615040a3e4c0f388f583f22482455d1e707e20f841f488f524320b044ce88ab13561d343a18433134e143c4d9842b09ee4282455d1e711ea195c45548f58032008447b82e311ea23c40f1818700dd22ae33e91e70e1e486416088ab01aa0abc905868ea4330fc41f083e900f639e409d8099207240d490c850ea447221c42a51d9a3b2096290cc745086547de24d84950e8227b633692209337006401082b700dd0b1e12282c693071f94449c895112525f6252813b01f125c605080f892db1dfc3fac8870fe9257e3ff885292b746941c6495781f2254e8b38770915b1dec3f187fc9123035c8d9487d8132429a3f7c839110a206234bc69723811f2e03d87ee8d2f0d3c3e8807b1256486434b88ad23ee21f444889708d2f01ec49587d10d0e0aec8f086970cda255c4a99223053e1f2a4a9c3e107e213744c9898312fa256c4a9495787c20fc426e89af12ae266c4ce895b842a132439790ac915b01ec5258a1712da1cbc448c2150fdf3a7404c8a0f214d1f2e3e8807b1256486434382bb23c21a5c32a866d0cd61fbc4b889f9132608541aa87e910fe1f2c12c80bf11851fbe01683e100320e5c12287d124321a744af87ef0fe22244456895b13e227b410a872f212214bc36148ad8fde1fc444888ad13061cbc8ac495f86b20d54397821512bd22b61a787e90fde21fc3f887cb1122096412b80bf115a45643618531141521f6394887ca44f21fc3e5522385be488a912c0bf04b11f5e44a87d6a4470b6416d89932446252a43ec2a90cfa195c347887d10fe1fa41ac82d905be0ba44bb89272447061c0f1521986560cb44ab5207833a073a8fec285039d47ee1a48200a3df01ec71cce3901323c928f4c187127124067a081191dd915760d6855c8f330cf44a3426b8ce20adc125830d031a09aa3b3c31b0ba5121605d91d304b1081e8e08485040e26f43cc4207890a470415b89010ce2480c3b38a3f040e291a3b3d1c1056e24043389203090a081c5238766840f1a1c1a08206928f06a411482009203240424291c106220adc4a08947239b1a148e64947928e1cc42bb8a0a927b28fc3b3ca4f0e3e285a242c901090a0c3418891c1046a0adc3b3802b003247a42e0819d039e06b449c8565127947a624291c1046a189c507c3e907c2263e1e4842e890b1d9c8e089bd1202)) (q (ReplayFast.packedGroup 6 0x1dbc02d40158ebe00523adc75b00291d963b280148ec31d8400a475d8eba00523acc7590029467e024839291e30df4478455d8d1215728cdc745233d1bce03e86f295e70ab457951978d12465a8afc6892335042603e8108820b01f4082410b80fa042a086c07d02190eb61bf83ac811b01ec046409580f60252382c6870e090b5e12682d685ab093416a470d8d0e1c32083c07d020d11361c0844c87230df41c8470b8d0e1c2a059c251016509b6125826ca2a31a248a845618d1215822acc6890ab1453e344914e8ab71a242ad455f8d12157a1d5c37f07550e9e1bf83a68a530e0c294439786fa0e5a1cac37d07290e4e1be8392811f01ec04749af80f6457a245c68b0915191632289aea4df10744e649578e8e26f2103c70f040d219e22784de90cb179c2818865107b219c41e43fd822202844ab807e80f301e486490791b9637241fe810f24ee3cc4088926f1f3149de0319275808a44a61e08070906b0a6c13080c68f3b12b489443fd9b9637243ce88351e620ff4937c3c100ee056c55ec1cd038a24860a1813f053520d603190d7008a01bc03881c9077a3fdc2a590bd0a6e2af41188a8c87fb3e6405a83fc8f3b04a40988f991e620ff61fe8835075e42f401c80a121ae01dc297807f24de23dc3b8816107aa221409c879d01f120d685e806321ae0f040388077008e14bc41a43fd9e620dfc86b83bd07fa49dc4904079a0f2372c6e480791d4601ec02e9275021e4a0479881111f320504379808d003602b40ff81fd053649fe0e6806ea4eb372c6e4927f250249d47985281a4a61fde0e681c5124e1fdc0ac5275a4ea435a93fd0d702623cc493ac465217a14bc93a525f80f6497a93ec3d907ca137a93dc07b02821bcc0af8023015a0d8c1b8808d24f307f414d4869907e21a293bc52b24eb410c930c59711ed48c637b85e68fef249c03d836304520a6c032808c80f301e483c837508ca48c43fb923d821e058a918d23121ad1fde23290bd24c2435a232c04907fa0df4232923c80f301e486b90790fee48c61d79230a4e70dc492247f7a17a00f486b837b0a5e0e343fb887910ae463c938c597208549be0e4822f046a152c5b6526d80960662461c13902b501e604090d7118601e2922c05f24dd47e60a2850c91870ff41be810f08ca139c26f84af095a3e6437581110ce24914798407991863a34751926d00f23a7c1d88e9f00ee14bc8fc526d878e49b474f48c38132230a937c0610535492692480c89187230c1e390bd24db0ebc930c03d06f614bc1c6925d8fee21e43ba807e8b1715542c55249804601ba461c8c300f2492292cc38d249f46942d75249813248c685e80770a5e0ecc8fcc1c9106b152c61f8231169101e61fe837d08ca01241c8407780ee005c03c419f8d7e13520cbc19f003a065a001c003246220d48fc840d0c0a44da91fc6710de147e641a8605223144a62558652a19744a4206840f227120d620284070c16449a3cfc75321961d52048c8870f3d000e0018411106a02442078eaaa3570df41fb8390812320d4001840f081a439c048810f24b91efe03d84b502a21efa048c8350122000c918840d21ca103420192492182396e1fb92588ee7221c3b949d187020fd242dd0bf0d72431a41ac09100061044206923f13a23b6c41a810f19b246ac08b811d07f2396c722807d095e02a4379810b068a493a41ac40d08220f3c1e692611da61afc2d8885910ce20d426b844f079e16c442d883f0ef201fc01b803d23f23ad2930c40d0822100c7da9249078a3ad24e8d261247e000c207841113a1454e1269152a4d726fc4eb871b139d27460878117023a048c72f8e491dae01f40a289d0a4d320d443387f8a4cf00f403f5261800610442078091247e3b849308ed708063ed492483c51d7149861e783cd0d7e16c442c885b10ce20fc41a877909ae01fc2278037007a47e475c523f8006103c206923f021e49749305265856e058a931c10f02b51efe3df8106a4c3043c03d8117023a048c7e48f632286497e0a089d0a4bb05340ad523f8122000c207840d246248fa92dc6bf0b6149661e1842ea47f0f3c1e69149247e450c35f85b110b2216c433883f106a1de426b844f00fe00dc01e91f9221d48fe2018fb5078a492488747b7a47e1eda92bc6ef03ce2dea92ac0cd026d494e02e9251808a01ba927cfb909c50b4e126834505a5493612682d2a45f11a426e42d1849a0b428fcc37d07ee0f141c84a1b83ce2a42048c003080a024420184111d46103491790d48123000c20884050122103c767409180f6000c206840508060f3450d8139029a05047de811700ba02440f691f920c1492e091913090e721cc319523d878e0e4291ac025033148b601281948f7f008c0474003800648b491887bea467134c419c8331035215642a88871035000e0019233247a025c91a523d800648cc9259231247a104c895524b800648cc35f9231223e104c891495ba31e14bc4ad5249879e00f48c79247a2c601fa922c04d072d1e3643c878ca46748cc201924387f2263a920c79d247f22143f9482b90fe20aa91ed11f0d7e449a91dc05d233148e625484e2a46f123c3a8409380f6024a91acec30d7e3afa8fcd1f905821ef43d180faa46744a404e92292463100c917c14d139944a61e5911b0826445a1e5c409080e44a2001c0030796) (ReplayFast.packedGroup 6 0x234211814121aa12947cc5301a08601e475192ff80ba4bf602483c700e14bee2f2886110c61ee4401917925f3002c1d052f780ba052c97ac14725cf222c0374079a5ce432403c8878a5e7100436d85cea5e3150c8cf52c38a6a0e3203cc10f00f243642ce841703f24bb485e803d00fe1de48c181d302ca059c9618ff6a5db012495b52e7812e41e497690bd25ce4362977c45707154b9e087803d00fe1de48c1809720f2104403c859d03f24b9c0e98ff702ca4b0e0ee81c925854bb603c92e91fee4b9c86c52eb8eb24b8a973c59d03f24b9a974c04903ba150c0e492bea5cf043c01d816703a64b968c992e38ee201fa970c4d9095212b496fc70d0ea54b760278543072d4b6e3ab87550d461c3296cc3470d5e1c3241cc8390f254b5e291855aa5ab0f641f385d2a5a7023c032829aa5a311b41cb52cf8f460f5a44ec04711394b362d285a32597117c2358652a593128c07e52c7875e01c2960c53507664b02962c7ff0fe54b0e02381990a5601bc03b805100c60ebc86492c1871a15543f987ff07414afe0cc92bd804a01ba94fc04908da4a7a95dc6730dd94ae61ff804f0a860f1c1c952a7a54e4ad2439c04110e54ade1de806300e14ad6050811501f14ace14d92b181b6037c01a52af8286042c956c7f109c54596044916503a54aae35c86090b694aa62d484d6a54f490421f52a5804601c2951c16703a54a8633b8548a53f0f1c1c8529180c600d2941c7b90b2e07bc3ea801303a5455e2cb81670eca205a86bc4a309423e643df90d4910f205c3e0876503a601440f6808c8fc71f8c0e9487fa48a01ba439c5af234a10fa3f1c7c1102d0f3e37e87e311310f3609291d480f3435c4438078874707e40e9407980f2434c1d18ea322ae0f341e7840310e605340a090d51f32103408c90c900d221fc03f8037007a42f41de807090ff05047cc81390ef21dc48c1916701f2003c8cc81ed10fd21ce8ab8403074621ca938c3590fb21f9a8abc3a31d4601e48698dc91b964a7c09c81411f320464938877100fe00dc01d92831fee41e402e806f22ae072c493527180f2434c08c90d724e24a4294fc3a31d4601e486990d7139a01742118421011a435486c90c903da12842ca837b0ede21a42aa85e4a50700dc01d8ff7113b017494143a3913a0e8a94ec4a301f54a661b88162a52f0724865c3c700ed163608f803900fd151609290ca88f31a342c644538a7a1514329443f88ae0e3a051c45308f2028c21f4835801e05da1d1c07921a6435c86c83a310f216546e48dcb2532043c08c811f1f323cc40a1813f01524a5c022888b10a601bc2d78061106a14c47fb4835809620d294cd2990b2a01fc000803d007642f47fb81c900ee0ebc1de90c90aaa0e84821880703f24a6e43485e4a53304e42ca8771012e41e494b8f9902324a4294bcdc91b9605140a1813f21aa222c250875f06f20dec85e90c9252b012403183bd00e54a468b384a3252203e21d1c3a310f14a4e8b384a301fa4a46008875ea51f128c946c0a101f94a2e2aa83a0a5130e842f2928790d2201a942c047250549ce0e4823e8747056c86c83a32192043c939806300fe00dc01d8ff7250707240375273a1b2435c2ca807921a61de428885b10d72436c92fc37502c10e8e86b807921a60e8c0ad51d58152041a1d1cdc91b96043c1d1807f006e00ec7fb81c902c2469e0378c4986c649ca1d1c05706f616543bc877110d21ffc3af84a121aa15542f183a3111b1bd423b850c90e72734751407980f2435c4398c4920f121ce03c887321ae058c1ba888ca29b12941fe487f83a6410a0b7c16f0eb101e66e48dcb00f221fc751914d02823e6443b8f3124a6455c49382b72379455e10681a9038643640f58621163207c482144f989f21d7a8a6c87302b5025621080690129432e05480c89f7314bc1c74c498bea436244ec41721b1225609c83fc90e721cc44390d6911b180486d488b838a073414d48878bde4362442c42100d2023a439c1311e6204a47cc8039021e01fc3b8916710e641e4442840323aa04e44e680971d45221608790d702623cc401c807f0ee204a47cc887f1d4621dc4e684230842435486c90c9094a16541bd875e90ff21cc43cc09720f121de09c814d07fa21d625290d490e7083403c485186f22142437c05d00e10ff601c83fc90bf1c3c901441f883e469a1c5c37907150e3e1bc838e87130de41c4438d86f20e3223dc68308f5213e34191568d1f19f4347447d8d0611f237ec67f0df91bee33f86fa87470dec1d1439d86f60e721d0c37b0741212e2b28c4884af090c12b425b8486096a1cfc37b073d20fe195914c901f049492f47f1849a3ee21e5c3cb21951efe21187be879710141e5479b8fe21e6a3f1c87f101d0a0643f828080b721fc02d47658fc61d923e0c7e30f811ec63f187b08f4f1f8c3d347838fc61e0a3eac8870fa91d6e443875a905b212c416478990961e223c3c86f0f0d202e437880a90732234439482f911a222a3ecc88d0fb11f0e44a87c28f5322543d44823907e22723f0c83f0fc11d7643c875c902b21e4427480390f2200a3afc8850ebd1d6644287589027221442f4811910a20e2319c8770c65203e43a8632894f20bc253443f904610fa1ebc81307ad203640883d68fab203c1eb476f902a0f5a3afc80d07ad0a063ea828080b7))) (q (q (ReplayFast.packedGroup 6 0x104404453ed812e3ac29f5c04107154fa602580c6a7cf029c06353e58a5e14c46a153e38036005c07253e1881a3b6a1d2c48b074a12729efc59508121d7a9eec119094603e29edc4a309a94f6625084070fa9138627083dd09cd037e06f8070a7af10744c753d5883a10ba9e9c6f70a05204640887f2a7a31dec4354935926a01fa9e7c36b04754f361e48077086a08d40b093cb829e052444553c982521bca9e3c057073d4f1625a81450a154a3e94780c305c6135a95ac4a325694f0e0f689aea7830efc21753bf86de058a41bc7a7106d4ef60a78160a7770f2403853b9879201da9dbc38b24d2134a9dad3b102c54ece0a1813f04be491497353b1808a0d8c1b583712622491405392e6a75f050493752afa55e041a9d6c59703ad4aa6954838ea3a7474c12d45d9a3c206522e8c5d107be17629d5c1b50ab54ea60d481cea74f03b4290879b10994e9606b82a101d21e443c9882723ae11ec3158258a74712d408453a181aa03b2352c6a50d4e0fd29cfc3370df54e760f881d4a73712843b7539987f210ca9cbc6a1058d4e5632f84cf0d8949d60349274a7271a6c37d52258cbe0a9c1749224a7231cf41a589c4a71f1964074938da4121a3a9c5c71727130cc41ac4aff87ee467a169c10105a51ea63d48aff15f6159457c47a98f5215fc2b98c3c8f53311c2b48c40827b0264076813d0f521e423f7c407085a1fbc27f53878e520aa4347921106b14e163518708949f128452753838a2610b23b2c76510114e0637b8c64a6ff0d34386537d8a3217f4216537b8ebe214c2d85339a67247529bcc63108f54dde09484af09bd4dd622e8467262913468c384d0a6e704940a291d4a6e305040ad53138bb2174c3529312a5d7059c975536f88460534047536d86ea058a9b5c375047d4da63af8818a2af02842519156a6cf180c2cb85310b5e1ec69b087b110b94d9636d84dca59b150c0ee8397259a174a9b1c7790ee21ebc3ff83a10ade158c0bb536182ce05da9afc80310391306260842ca6bb010c29a917722f60e3292cc3790a5e181492c535b804601d29a6c67926994a6e94d876ea6b34b3c07e524d8d5249329abc1672683010c9a044b38b2e205c3d387c109654d168bd8176a60f103c98344b3a68a03e2258c4b309624cd29aac5970b5e14443b75353808614dc1c753518b2e1d7a9a7c7f321a94d360c891c2a697165c0e95349878221ba9a3c06306fe0f0420f5345801e074a9a1c29704054d0686a917b22ed4cfe3db838ca67b204441846af8eca1ff41c643478d5e0d1c383533b869e08f299cc34502154bbe02092eea66f17bc2d753358a7214fc329530181224c021ddc3bb07214cce4459252a663464c8c851738b2a45ca990c04906fa0ffc8cf83910a724b3499092caa65f00ec03f532d8076497486a532b8ef601fa8cac59723294ca6209875ea4f3023c93c9198a64f4c5c03f532588c64c5293cc34924f14c8e023805d22d94c8625c83f4a63f04b4054810aa617129407c48298b3a074a412d31507e9116e21d847b08b6209441450d783ba0662869c3470d5e0b427fbc04d07fe11b41c84f99804a066a798c04500e9372e054804508d20322239c4010dc211cc2724dc98352080a43cc343041121de3c7877682df05bc061487582760ff203cc87900ba21d403c8dc91b9601c403b8047008a3cc43fb8877011a05640d48ea3856e073a43bc14110ee3e6243ccea31fee21e2864c0c70cf6032285ec7fd0ef616327fbc87500f237246e58077039a056c0b1836306ea222c070849b092a19b49014875878e42f401e887521a64c2c1d780791b92372c86b8f31008a494c0dd90c91fee14d41c687fb0ffa1ebc3bd817b00fe094c08c80c701523e6286bc03d00f2435c22b838b0fe6459c0ad813902824ad47cc531d829a108c4e6527b894a25c243ac3c7217a00f443a907926160ebc03c8dc91b9649ec7fb81bd0a6a0e343fd87fd0f5e1dec0bd807f04a6056c0a08f9902223cc498cc469019549ee02e8047219201ba86cc55516e943260e181cb2087249c0ad4875a6160ebc03c8dc91b964a047988039113a3fdc86c887521a649ec85e83790a6a0f041c690c90fe6103c821527b80f237246e58049263121d69858dcb1b9201e4940889d1fee3cc401c83af078e42f429a838d0fe6459c03c8dc91b9649ec0ad8f990272053443a8970a637103c2aa839ca633017403781cd038a249c046822902b14c2e751930b10f14c5e456838ca62b1694989c5a30ca54c162009304a623031c064867b23854c2e1e390bd007a3a8c1e0930aa61f0284088897ca61b06540cc854104d94c2e85e80791b92372c864841100ae058c1b18371248a4a147fb92c121b10e8e2ce816707454c263ce86530b4a0fd2983c59d0fa94c162e985d70db61892978c40f25811136241844ca4db0ffc97840d1a4da09b2065c0d10036032a25bc4b70ca5274637086cf0f3a274432943cd82820f32981c3430fe1410e03c90d70ebe16748214971822225c24cdc04d13354c0641d8500a4eb10848cc50d587664b0a03cd04300f23a8c02e9301110a04e40a6814121aa3e6425283fd24ea3cc2980d04300f23a8c08790c9260242f401e807f0ef21dc43bd91830ffe43641bd805d0b3a103c40b930303da074c00581671fee011c963928b881e4a2a981c05d2332) (ReplayFast.packedGroup 6 0x52a616d94a891a707940b688d3062e1cec4c38a2b053e52ca469c16d145e234c18a8987053e198412b48d3869e238446983210436061c48954bd8cc20962a5dc9a10fa228caa5cd1eb06b152de8f39473138208544b1549981323a3283cc7e5112652641028962919f289c10e83e107d2282c219842b119e41e2a5ac727141552ce32d8256a96352ac03c54af856252b633a91c2a95701ec04c8eaca9530ba44d0948d145d529e49c822f03cd529625183fc948f04cc52354a38e6a528632d9420a93f07240cc549d81e62382a4dc07d00f639840888e4aa933177c39086a1273d51ce03e9472a92f1a74163549586961c2aa49c71729231a6c37e48b586860b5a10ec217043e08744b189c1116a244aa47c7692741523603e83052371455e01f9156a9170cc48eb87e706b152268c9916703aa07441ea800f01f9473e8e780e6a7974f2c0375487a2c205e29c3c657270d52163668750948f1b7c271493d8d421bf2140ca47127901561598679031a09ba029c05300aa0a0290dd21b06b9520e15a826ca9030ad433791c28fbf1f7c3bb547f87e60f84159818703c607a48e182310cf219d42e7547da36e0b541428637238551ee0f6823ca8f319ec06291f4a3a34744073547785f2479aa3ac6170dba1752a39c343236d51c637385d4a8df059c8bf546da3462032a34c04500e11c0e381814f0a1d4eee38583411f5b0d340b04805a8d2201484680971d6e01747d68f45221b01149dd4fada8d2201484680971d6e4ebc7d6931d221a129420e805d112a023aa35c1ad039d51a6402908d28cf02748805465808e09740e58194a8c7059c8bc54618dca194aa27c141024e041404982c904054f361a9944ea73b16749ce53c380a24f0a87bc42100d222141d3813908ee1402828c59d02ce179480481d2900b20148289101279a0ed487b545f80ae4a2a9e6c3c12799516e41984d4900b4144880880528b5515613180a927d149ee087807e900b4144880931d221a49ec28b9455222644241ba91bd02c63d14402810f0072254a93dd05122024c7488684070bda10b440d8091100b4c74886805d100a494c7a2945f0272050493d8faca8bf0584116808ca6d34da4216545d8eba1eec0eb5235802e48d2a2bc0250aa20ea29e6c80500ed414640293b8a0131f044354b6188320efc591c063075126be2918558900b37bc6f6822b28a63adc0e49009100a0ebc591910928ba44048888231135e43dc8af8555279a4434a2a8b60935f44440318071008a3d142c690510ef2460c1d14805a8ba440488882310456201475b89af00ae43dc1df905103f22c4a4d7c23502c62c8c884823128ba44040e490090076444430d9113021e26bc09790c30dde1af403f8b510ee20efc3ff928b21ed26be11a8ded1bde05844d78abd1f5926be11a8b232212128c7a2883d912a0582402cb232212517488091110c36444c115841d135e515c049814d00a243dc09c910d2516103ca2a84a10dee201441e85029647517488082350462517c0e49009039a058c4d58131218609a47a2825507922c8aa2fd111075e3ed420c90f722be15540e481cd237a40244d58f45218609a412a8b2aa8bb08ac6f68def28a6516e04c8eb6a8b301744d7545780d226baa2ac5130a2a440430d9112a8a701740e681c528a3249c046544f8d7a0bca4d5c36b13550f460a1815880230f4400883d302360b04a26c7a52897460c0eb411b8582046c07e5449815a04fc0835447856609a2a22c2630329510e097836f064d05a60e181690329510605380cca83b1674a0e543f8a8214ec3294865811e466409c81ed10c950f61b7836b0c490e560248394a8771afc2ca8934a873102497788c926f950de15581bea43f01f425c82cd243d1a7e1fd86e70266175c27185410a761e721e7c69f067213ec1e754358b2e0b041eb876f0f46460c07e800f275950ce250819ea86321542d7542f807a0e2aa16c1fd124e05829e0c419278150ae0878866a85345c4912542782822212a12c3dd085d508e0a68884a6cb1b742e8436786ce071c11f4871895209de200936481df0a8443840e781de09dc073542185461a3aa0fc4190836122aa0ec6f70bc5506e017801d01992a0e12a8a82a83301a421083a6a7c310449f0521fa43e042a7ccc0171f31505e20d842e872f01241cb53c788224f1a8f8c63d0c6a249c9374b59814225f259bc6e70dca151a590c13501952c7e32c868e950f2a1c734852f1ce52a1e29a85311d6d0b7658f82dd15060b6c54342dd963e0b741708b209667092c12891f0965f028401c8b2581fa254e4a9807e952b092c5928a95165e0b945414b1f950a2c7c1738b32952b2c9417182e115292c96126824b166e2c7c1768a848cbf197c5ac86611649197e333865f165d50560998322968750545a18b2f05b62cdaa0ad41516660b8c590541585be0ba458f445b89ea116aa09c097013a3342238c13108e20134067541182661b7c2705401a7fe5002a07c7a3103d50360de825502f5502e12a8e3ca81314bca03c3b7071950163d78172a8070264754538da71a03b2a00cda7013232e29ffc097013a333a9fec7af0ef201fa9fdc68b0d0a125a9fcc0dd00693a669fc90a301323a629fcc09d27ef025c76653f581b600d23b5c4670f3918ce3b58632a7e713cc42753f1841e068c8d953ef80ae)) (q (ReplayFast.packedGroup 6 0x13cc47f8a0101c205541a489630bbe07dc51389390e8e171411881e91456244c0b682a9037d0d5e0148a2f00321c3c1f983e10e761cf43518a2b144e0aa434786550cb619642c2898713e2244c159826d28fe11a42e991b4865f11a4136432980320dd41978019005228bc19489a10e96233a197c029145e0c4449c432980fa0bfc8dc4213803200a4517873f14661d2c513870f066a1a8437d82130bbe258a180c32b005228bc00c870f06b20a7c161c987062e24e2156c029145e07eea468938817301f40148a2f2372268400c870f06560c041ab402980321c3c01480b913821d0c5158657055a0b0c0fd888e855b0fcc35b83e10052006405c89c10e8a173c16c82ad12710b0e0148019017227043a18a2b0cae0fcc35b83e10e8a173c50587d113421a7438786c5099a238449c830f055b0dd40f340b980521f444d0869d00321c3c16f832b141622e41538359270e1fa43f38a2b0f2a20bc8ac89f1091e2804029c0d701d900a601489c1055a258c02982d905be02e2029c2ad12c600a44e086b700321d4c3a8869505860a7c1528987122606a4115805285870b0c01489c1271628ca156c02913820ab4180c2a711710ab601489c1042a0ab2161c01900521adc3a88a0b1466270419887e50602224c4f89493091e13cc50042ad803200a435b8751141628cc4e083310d361c3c15689f106020d5c19782c2860328cc01489c106621a6c00c870f0fca1f9c449882f2926456427b82c385b20b7c47f88eb13410ab65058a3313820cc400c870f091e2804279835d13061bf2014c019055a258c1b98028855b084c1128938842701ec102402994661adc0148a2704260b0c10e88aa84270064489821306ea22aa014c3370d361adc00c870f00fa01ec3a68a0b1456195c0148913055a1a3c43d88930dfa13a427b84f311fe280419f81f381c20552014c0190e9a28ac505870f046a22ac014898703e64e7c44c81fb94a61a3c15788b883e7178451181ad00a747a40e74029866e19fc00c870f00fa01ec12182a3284221ec44986fb0dfa07cc27484f70fa623fc069833f02a9006600c8207145e014c0148a3280a7014c00c8207145e47041f883e100f607ec3cc82b712c60c04455893906120c3c4c38a13296a2384515885f0cda27c427284cf01823c640f78e42860347040fd82c3845e24e20fdc7d100a600641038a2f238227043968729144e28ac34b91e104620c7a029c019040e28bc8e08053146607ec4e0872d144e1a5c118893883f7014c5198019040e47041f983e12336173ca5340538032081c51780298e2a282a00cc07d00f652fc02987cb00520b6400c896303de398416094b71341006649c805300520b640f187cb0056006403d9473134207ec4e08799067a48540cd41fb85b252a416f8987145e51fc90089130436289a05cd473134100a60fd807d00f60b0c73080b900522384099812f1db25294725402980f601f473080190052043ca4d8119019211a476c40b980f601f41618e6103f624e416380b9061e52744d042c782720582161c053012e1f2a0fdc0530f9601ec04b8eac80a724e40298963044e07ea029c93900a6076c16194bf00f63ab40fc90ee83f70b0c49c805303b607ea161c93900a6076c106807d2966061c48982c3134251dc8db82d511d6270414283290c6e23fc152826d016a22e406a921a858752fc160807b00fa398404c8a0f1f85014e49c805305b207a416189c12952261ca3f8913058e268416f8a2f0b8a530451342c780fa51f2161c93900a60b640f494bf07e60f8403e807b044a08cc05c89630b9e2684a5782c1130e3984170808711c2055c47f40539272014c4e0823306d607ee1f494b081730bec8f3405380a60cac19894ba80a752fc49c807b00a6261c05c88e1062a3ab47ff803b02ce05e43d59193074643ba05cc0b900a6261ca5f893907e20f8408781fb0fd21f9c3ca882f0586046408890e31eee3cea161c317060228bc4d082c3272a27c433d938714560ad4247826f1172280405a82a70c2507ee106835a8173014c4c3820d127201f47d18317060228bc4d0869d058e1f643f3835a80a70d3c10694bf1272227c03e807b04860a7c1ab87e90fca489c3eb81fb1a6a3e8c7ba8e6103be00ec0b380531f9a165c3e188e10fd628bc2d9948d10a626843ac82c7017218a412c47eb84a61adc330832104b20afc05c945c8f870c0c18d89a1292e28ba0fdc20d053e0d5c3f48795244e07ec08882590cb6199c51589f1091e22e4500861381ae03a20fdc20d053e0d5c3f3882f0fd621b43f49227297e24e403d88e103f606ec111823112c6289c3e18ead03d252ac0fc85a70c251f0e49c83030636268451782c30cc2095c12c86c5007616348b0936083f72384106829f06ae1f9c41787e50f86224c3f487b3244e0d3ca5f893900f607ec4b1822707d252c40ef8303063626845178ee30586198412b82590d8a059c2c6916b26953b8e7718099227d0fa61f083e9086507ee48988e1041a52fc49c81ed034608f4a6185ed03f607e4a6294c7145e0c6c2e281e8a98f19849c986c314661a743e889a0a98b165c93094bd126907ee470820d297e24e403d8ead03f6077c18d859d1dc628bc47b94bca98700ec0df54c18b0a478451554bf80f63a2c04c8a0f20cd52ce0158019130e066ca54822f1381) (q (ReplayFast.packedGroup 6 0xf1457f804900a2015c0398e0513f2234a17ac2f5012e36e404c8e1b142638a401e86af00a2015c7028419077e515ca348d0f023e23ac3c787f9087e14ac29a8d5f0f17011ca4f46af807a0de412482470eb21e2c3578e05077e018ca348d0f023e23aa357c379007a092412387590fe632841208a0b0d5e43547158d5f0c3249cc511c1c9234d284e04c8e1b012e36e442f8e0500ae0f2442f8e05086a186471586af08ca37c2357c37b0492091c01e852f07661aba505c37b0492091c01b8049008e1d646f8934f1abd2806922807093f3148c8a749f18492090c01c811f01852706054810b23aa0d14022944925cd26861e08f30930f012ca2249838eea468c3bc87af0ba614ac4b18d5f0a8637c401e940692c7091c121803b02f1256e1ff929e91ff0924123837911d600563c7801491d70924121845701850f4e09689f885eb025c6dc8ca10482091412382f51c5223ac6e983d31abe011c0ee81c91b0e38ac9d691830ef223fc68789398072047403f48ff82621d868d3816287a70bd47148249048a091c121803b11fe38ac2008d8712b624e40bc87ab2326075c0e883d3010a1d824adc8ff1c560bd471484010076091c12187af02f224e629585351be2467c1e280991c35244e1de919e91ff00ec123824311fe1de43d7853102f123fe04b8db9007605b44758dd31942090403f810f023a4ed468748eb812e36e412282470486077c0ed8d871c56357c9d6803b0f761eb40bc80990a5614dc70d8df111c30f1457f42f5812e36e4650824105ea357c470810f0246047c08c8dd31a1e34bc1b5804501524ecc0ac42f5848a091c0ed81dd1b0e374c71593ad1f220bd2470c249048a091c01d807f0ef2460c6c381d703a20f4c04292ea85eb091412181230d7e0bd2469c4191645233e20485f921aa22e6464842c820b049c1648143020922ae038805f111601da436c2ff060e0562180c145096a049c08340f981f2436c18090c7078a0fdca0b80f921b60c0486383c515fe01248d58677256e01c403b805f2442126c22f848a90bf0fe49e0430181f2436c1e483011d5a017407c90db26de43a49d78fa3094a49bc09c841d007a51a47da8f3b21c64a9c29790ed07f64f52180c0f921b600f4180806308320efc7da90e328d23cec22b811f085e01c41fd804721da3ffc92e935287770fec1dd430181f2436c1e490d1060221b41d9803d10be20043fa90d51ffe227e023916c90bf015c42f486d80ae0ecc00b8025012e420c43687f30ffe217a436c3b3007a43541c68fff0a5614bc0e490d721d9217e94590ee8fcf0d2410140f9813a02648418ead01f201749b790e91bb6376493a888503fe04e40a3814126663e8c8a68f3a81f30264756809d210643bc2fc87e7218e102402e936f21d2434442f808d027205047d184a501f222747ff40f9807a43bc6ed8dd921aa4b043f9800922ce03e44b8810f25023cea42fd0ef0aaa00f40f69047113a16747ff85e521aa1fd443047eb8aaa21423f3c0991d5a027484190ef1bb637642fc87e7039a0714a298927044608ac44290d122be43623f3c05d0fb3012403747d1903610b23e5c419074d1f0e02f941f09351e662aa81f9173d1d961f2808e8d8b45dc3d687ba8d43104c94d469787f64602314c38115ed184e3b2928a8a170dec250840d0ebd10c602692d087d312d49b943bb8c3210c21acc3ff25b90d5e02483ba86534d141c64301812e420a161c37912b50ab61da928a843b165499b421b860a4c0a109c2c10b3a4d620fdc51327be20c4a1941f781520412079c4870a1502e638588f506820c8a00cc019127100a61578b1e803302e416c8029145e006438780f313821d2c3a48a27145607dc44c8a530b0a244ca3f94a1130d07de03e8029145e02e416c91b9134200641ba821281e701f40148a2f01720b648dc89a101e628cc19a80190e1e0b6c4c3947f1172244c15381f724021714113820d03d2258c1ae816d03461fa43d9943683ef00a451780b905b201f48dc89a105b6261c45c82a728fe244c33a834f01e628cc19a80190e1e289c10d87550d2a0d7413687e9016a1e5407340f380fa00a451780b905b246e44d080190e1e1cfc39d873d138228ac513832b05b60d5c1548939130e220ca3f91eb1226086c1ae40b9805228bc00c870f0652270405c80f314661f4439d89a114560c0415487e914a61a3c32d82c281e700a451780f303f62682079c939043a258c35080190e1e0ca44e0833101720c043f288930df61f5c9cb81f7005228bc03d82270636289c47085db01e6288c47f81b50692082a10ec6a100321c3c19489c1066202e418087e511261bec3f48a5303ee00a451785df144e24e43a38231062e28ac4c38af30cb61a3a0fbc029145e006405c86df06522704387807b055a268419583010fca1f5c44981f714661a849cb82c50df608144b181f903e224e474a831b023223820fbc0b90652270415689a106021fa49138019005228bc36e873d144e234c49c40b9805228bc00c807d237226840fb80b914661cf446740b983ee0ca44e0807d005228bc8dc89a100f60d64513821d20f202e210ec359043a289a1acc029145e07dc900893883ef0ca44e0807d005228bc8dc89a106560064387807b041a02e43f487e514a61ecc3eb889314160d5c51986a1127a0b1437d84e909ee) (ReplayFast.packedGroup 6 0x108421185d30baa14ac45c86cf0db61c144d789831f22386a4c1c03d13063ffc64c4983913a3cea45cc5d30a5600f445c8d791c3637ec7e68d869173174c295803d130622e47ffd4071f9b1fec7d1d18312c522e66bf8d81076e17e428988b90719260e01e8dd31c52048c4c1807e9f23384471085f70dee2df264ccd751b1a36045ffc5550bee1fb637b8c808f131fb41208bff193a1e225ffc3fb08651fde02e807b111601b49fa47ed80ba023c139824904820de498e81410f1232546508c9f1932324420484a5022e084a3c4c05d011e051c8cc8349111649e41b8823e84f319c42a64273841a020c139827905b21fdc1b582f5013e08ec93981c5039a1e240ff87ed06aa2ffc93788851a9237ec1d988dc97ff090412283850282249c31a863f0c823e4416b854d17fd3e4629a8c9290db237444e8d5e8fef109c7c8805d04820914121836b05ea49cc0e281cd1f46249c04787f707b20f9c09785d30baa015443685f917a93e8e64983b711bb091c12188dc9f230dac9398d5f0a6a3cea7bbc7bb0f5a05e27bac50b10313cee12382431c36357c1db917e9e63098c0cb432980860ca2771c71529153ab601f940c854b0a949f84e618542474a725c03b25d538ae02192c09c0b010495340b9a43a02e2700c413283921d62528874965f04445974ddb855e4e3a6ecc4072735372e204937c8237010c97840a386f6028a009c4a302350046009801084bf011412f4dc585764ea26cbc04321a910fe020843e9a6b0114a204169808e05a249ec33129250cd619a893c99c70cd49cb4a13a49e0e32273c30b28f1131618694ae810b19ac9104015802a338a041c083098a077c04244c5898a026469a8097010600f41bc8249048e36ac6d286e7142604cc02b84e709c61d6422783e50fe610bc1d7942e91a70f9c2ea4085898a026469a8097010600f4122824711a61b9c04285ed0c32185c6bc8e21002a04cc0fc84170b3a365a042c083007a131404b809911a61b9c69a85d507ce4e640418099098a34d401e809711a637142958d7906d602149398d489b8b1b9c12282470ba2175c00a85ed0c32185c2c984171af2388409981f91b2f076491c87b91c22218491848d386f2092412388d31c16015c1b586190eb249cc3f990d51a9d34d61fd84011c15219e2ce81d6810b00f41238243010a05e2309c2411a223244a1f45ad880251c217ac36b047d020e2d686131426184c20085ad010600f41c283790492091c02b8759012e1fcc68c82f5095e04a4433942e81a303440cb4a13812e02646ce885f1b49184e2d684c50c25258e2ce89628b5b00f41bc8249048e284c04c8d350b5a365c00a859d1b73258c3dd875d00a24a126cbcd971ae934d604c85ad1a6a365c0428a2f10be35226cbc85f1af134d669a8d469b0f0ecc1c64d35848e090c6fd85350c3245fc1d784349a470ecc9454d0980c60efc44f4cfb91920e32579c7790b3a512a509c20d098a16b404c88d292c7091412381d691d704b46e54083898a00f41bc8249048a091c04181171b9a23ac6e7813b094a03fc3d0875d00ae371442f88ff813201e2475c083022e026403c841b0d2e025c6c84083807a0de404192e291a7234c70040838492091412391670eb2020c07b48d39b56361c705480d8a56175a3d5c4af09c51d6e257812909c51abe09484af10cd184e04b8daa8b670cf410445ad807a0de4124824700ae1d6c40083b325160052042c03d06f2092412282470f56464c3ac808503a1131604b85ad098a1fe43c789f119ee0de401e8249048e1fcc3ac80571a0201443fd87af0132340c1df841915e60eec4b185371a1116b626287f306f200f412482470eb2014402b946907921aba262c09711a6131469a8241141651a42278063285e0ecc6ce8c9b07a1131604b8613002a105c01e84c5023e048c67b8cfb0b5a34242ca852f06f20e3c26384cf0ebe214c2d945ad86d6077c30c927319de16b496144c5812e184c00a8417007a0de4124824711d633dc47f87590eba1d6c4298801098a34242d6838d251614d46808a1300c62bca2d6c3af07660eec20c8d00898b0de42ca852f0bde20341c784c50b5923fe67b803d00a2015c6808419077e2bcc1dd8d090a6e01fc8b0896291d700f4475878f0eee1632280c4a10a01234e04b803d1a46234c6768d19023e4bbc21f88ff075e014444f85351a21234e04b8613002a105c01e83790492091c08c84a311a61e843d1878d0eba0f5c47580570b2a33dc6808d091b0f10641df83ba9a47025c6918d358792184a691c03d06f20924123946900ee0144031875d0f4228cc68c8d230392435468846138c2634d4031803d0132340c21f80971b4a4a1429a8d489a6b026401e8d031bf6047c02b88fe8c27005401e83790492091c04c92771bf6015c1d9861293e3115c4f84aff8a2a4f4a57bc03d023e4bbc8dd88ea95e733dc44f8cee946704644694a2f807a091c121853502f128ae092814303ee0cec0ae4a278cf2151a20fc37f083d0f460229469024a22ac62483d094270f046804a0b808a1512469c249048a4b22357c099078237ea17ac3b31b2d00561208ca1012e02646dc8e1b142638a417a8df107ee01241e28aff235622ac22782910d5e4b5c4698e0506f6005494f8d0e802b092412382430072047c00a80c28d5f026470d82f51be2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8417782150f1232ca178c3d70106005465b869f0eba334c1fd84a7197a0924123803d06f204a425784e309be0bc422787db0fba1f843ac91a30ef201441c5807f075e0474a348ca485e3091412186b70db60bc41a98ce88ebb1a7c00a808307ae32dc2538cbd048a090c01e812300fe1de43b887750fc2459c3c693cd05de28cc4f88ce91956329430a8125043e2a4234fc01501060f5c65b809d1999129e04183d7191a09041238243007a1d7466984010dce04cc2538ccd09c613841f7844f0d3e175c657852b22fa0e3a3aec08307ae0924123803d06f2129c6668877195628cc3d0878d0eba27c4028910d194921de1eb8083002a32dc6498ca50b1a21dc4f84c93824e3234120824701520114082825f018e49141319469195e20361d7935c894f005404183d7013a32da1ebc3d7101a1004253809d164a2a5a3efc07f0fbe0bba54bc249048a00f403c931d1c221abc54b8d248d5f0924121803d101e340c357811d018621dc03f4b25883a490a57bc12902821bcc011808e894f0f5c00a8d91101a0924122803d263a36bc2538d19152f045c2528b24894f4c746d78d9101e204a425781410de6129ca248109110a02c408e848b25b229ec54484fd152d20361eb880d0c27027457b93af007a4c749379459027207b46498789192e184c68b4c9d839601ba64bc249048a00f46958e27094a254c07f4c93813a2bdc937814b28b24ebc20e8a2f09712bde1228243007a382c03c812300fe1de43b887750fc2459c3c682ef146627c41a78d251a0621ae0a0812502b920361eb8015007a36446d581230f7e3694318d3af0c611efe6c88123007a21ac318cd190c27254c51943d784920914123803d06f218c420086e702660f5c3d287bf083a3ed41d784e309c20fbc24f84ab095a113c2eb838b0ff61fcc3d791670eb20144047813901fe45dc30947bf8c621b9c20081330f7e18c43738401026648e41eb809d1c221e9469284a500ba0924122803d027203fc3d1877700fe1e848d19167080200f40888d0328d20ebc8c8838d07de20321ebc63102661b9c20080150482091c1218c9707ae10747da83af09c60fbc2eb869f0a5645fc69d43d7802a18c43738401026648e46d78249048a00f46d287a51a3212941eb80ff02721efe4e683e509c50f5e20383790f421e8c04891a307ae20ec2c985d70a560e341d783b1085243dc6ce47a582661b9c20087aa8c631e9400a8067013a1efc4c1841d24de51640a581ed145e1dbc3188789848a091c01e87888c6349bc0a594591a2e28cc3d0878d13e218c467a826302d2080a318c3c90c611dbe123876e945f01741208247023e04646768c9128d20ebc929935d035234440e581528f4b0054033809d0f7e260c12482451a564c7493794591c4e04e40f684a501fe1e948c18245048e07446bf4983807a382c6928a330232254a3dfc01500ce027409381410f7e4ebc443c8850492091c01e83791c1638446bc8dfb09421034443859d1c35019e1248247007a0de46d580671a3228cc08c84a30f42459c3c691a30eba20c44f8805119ee4dbc6d789831b4a0fec9eb4983825e144c2699277089e36740658d9704c634ea033c14110d6369420e808f0046019ca27486b828222146ce80f107622bdc4e683e5094d1e2697281d08edf00f49fe91768973373408b8d2a896f12e425b463199de18be02e9468897f0f741f785d6894f34641e68cf68847007c019819488070f641f385d685af19e48e1427d864e076618f812705ad06be31b86470a99054e49392d280b71a2c070829a802b020c1228247007a016c0a98ccd0c320054659859d04f632bc0e48d09047208fc66381ed076607643dd91a3067a0e34105852b035e1e2a13dc247048600f429a8f7712c509ce01e93fd145d054e02d80830492091c01e8379196600542ce83b711ba36e4657415188021b9c099923880b709cc30c805b1c3635e44b187bb0f5a28bc44e8d4880b7054413986170bda020c01e81530812016c21084230f123e8c410889d076e23742168d550a2e358a02dc15308120174318827d049218bc13d8245048e00f41bc808f233204e40f684030b3a07643dd87bd23061ee48d1875d0f4620843b788610bca179c98e84bf097a0edc2aa842d00b613b42538dcf022e03da201c139263a0504649415184e6185c30c85ed048a091c0a884210846100c6bc8e1b1c4237ec708859d0aaa380443087b903ad100e211842108060914123803d02a61e242ce83b711ba22744c18d471ac607b42aa81d90f82355437b886b0bd121b640988188f1336346c08d75076e145c467889d1a6d054e1db886c82a309cc30b86190bda01741248241048a091c047919902720d240f687891af2327470d8e210b3a07643de87b90f46218464f8e1102a605449998d251a06044407b4c9f882648c23c4c27300ba46640f6808f0272185c2f68245048e00f41bc878908124c740a08c930b3a07643dd91830f72468c410876f10c2127c2f384bf08021b9c64dc13309c512fe1db838b085a12fc2768e26992709241228d8d1b02345c1db8517094a03fca07842c8f1301748cc808f06920edc3c488dd008e357a4c1c241007a0dac11b9453193e326c64989831945326628b88ce9307145c45cc3b7119d1e2602e824119424bd2139c2730f12100c1ec83e7083a) (ReplayFast.packedGroup 6 0x389e2aa8a369c431f54430458f8aaa163a70dd46d2309384609880c89c17101c9c14dfb8e7e27126ecc5172701374e0a093c889db13b42164dcf8252056a64ec0471939215642a85b49b9b0cf41bb4db980b636be342849a952f079c54b4daba95a032a6d2c927011a05846cec33d040536462cb90349b1b00bc9f44d818b2a103c3af4d7f88aa11448ba4d798d7e32ba6bac3410e15331e2348cc69adb04e465b46b18d620b526b3c16b0a510e26295838899db33b492c859520c933b63028cec9ac70c540cd4d5f8a5e17d46774d55a27a406488c83850a9618840de85350bf61554636915f1605353e25193de9a930a4c9a14d478ff614442da4d418a6e0ca269dc4a5042534de29b8cee815b02b401a4d2f8496093c0cd4d2b880a101c84b4d258a5e28a268cc18705660c5413444fb840616741a5929b09f6320268bc04325853446125824f0c7a193c2a3819a9a1f011405380c89a07072c0e1829a9a0309849f44cf78ffe4a2a67ac597254533b6297859719da00145094cef8b2a284a676d19523de4d2a674c3430405324e2ce8c92992b32548ca4cd38a0e1d42652c04703963292666c02f0329331e1318b20997b011c9a443ad88420eb265bc0a1058203da659c3b31bf932be2ca85f526f532ae00780c2994b09840ca412b815204ac9f44ca3895e0422650c5370b5d1f9e44287e724e9325e0f69274992b47bc8bc4c9383e21792372c76b09be1b943ce476b89c61dac2704c91895e4c7a646cfd71b2e415a579c07b00ba011c4a34a978496093c0ce4a338a6a3c0a517c03d0232260c4f8d18900fd260e251811909a9258e29a8f6e91bb14d480d48d386d60c9a443c3dd07de175243bc069110a051c93c43ad8d121a2c03483ac90530504084480d901a045c0918fc6901b3e8408c90e08fef0f0425347dd828212bc09486f30212008c3b792ac8fb73f2428b8fce8f7f01fc456838a8f4300f408b82c115e601fa3c4c117023a3b9a3b7c1ff02960232253c4a700ed1d76977924125691d6629a90228d5f41bc28b90688d3f077c37385d08c6342f497746138a6a059c19444b9a4a6129e93a81ff110a108402e81cd094e01b41d483a70c8a03848aa44a7839a49d40ff81fd110a10841bf805d00f6251c437805b075a1a242a887f687a7059c41442f188024c22177c4010b9e0fbc26e427b87b2234a139c4090bf210b2124c4a50ebd091e250859d265107462048405224503fe25184a11f79020e125824d0649019e128824d0215005601e8243048e0914041806701fe08341248ccd002a32f4139807f0ef2460c3f082ef042a07446594273997a0fec0878123022e04746698cab194a12bc1e980a9008a138c0a180c702c61b6c90a401581fe019c00a8083048e090c01e81e1196632bc139807f0f121de4108940484e7019c04180ff002a07846578249199a091c1398cd310be4d046634273823e04646528c931955092604e80ff8106019c00a8cb703ba32bc0ef8cbd01fe334c2008273197a32341248241048e00f41bc810f022e04746558ca5095e0f4c05489c107a2050c0858051075e1fc43ac919081ff048c1394067802a09241228247007a0de4033827b083a03fc253807f021e3ed49cc83af0b8a0bc427040ff84f610740338401002a09241228247007a0de457b93990b8a03fc087807f0ee2459c3ac8051011e04e407b8d1681ff10747da83af15ee0924122824706f21384271844f093e0e2c3f991670eb20144047813901fe345a178c44f07161fec17887f2894f1de43b882f1a3061d649e181d084f7019c20082f104f6027454b427b85e2019c200803d04f601e46bc86af1a4a045c03f87792306258c70d427b85e2019c200801504920914123803d06f2129c13d84b900fe1de43b8918322ce1d640eb81d112c601441ea81ed01fa02340a08d2e8973043c08e8117097218c425781410c264f24084802304360232318c24119da32449404613807a12bc0a0880f110a343c680896307624cc213dc0151b2207746a0827b1ba5129e1788015094e35b469b8d6704e63254120810f023a4a0467a44b9823a045c67b880f1a31129e0ee8d6685e3019c2008015048a091c0f086e705e204cc91c809d1a92384402e83d71a4a12945978d03101a51a21ebc1330f550bc603386e7002a077c20082451b4a359c09992391b5e01741788d19094a0f5c5978cf687af017400a81e103be34ec253946885e30914123803d095e0504442808d1b3a07b41d8933103a1019e033861309720bc403383d7083a49bca2c93af029607b4517878889730bc400a81e100ce0f5c20e8d3724de51649d7814b145e1dba178c01503c20bc2033c3d7083a019c25c8697007a3644091863089730f5c20e80151b5607741dd8d4f094f0ebc46e43d787ae027498e89830282221a1ebc06707ae36ac3df8da487af019c00a837903ba129c25c83d7007a048c03f87790ee2460c8b38a331a2e258c69744b9807a35fc25c807f0ef2460c4b18e28894f00f41bc82f1094e01fc09183d787ae01e2253c14104920914123803d06f21de43b8877523061d643c6805113e2023c04683e503da0f340e88cf487af35b46e989630b3a4c748c18dd91b9d0bc66bf8d4f04f638a2033c01503be019a00ac083048a090c01e801507ae32dc2538cbd05e232ac08b807f0ef2)) (q (ReplayFast.packedGroup 6 0x1aec35c8f3921c204441fc87ab1f414b4e03c811d1eb14b260bb803d254e14bc1c687fd0ef601fc08787fb0a224b2407c812325a245b47178e3127614b463fd851122da46f48a352c9807a0e343fe877b00fe043c3fd851119de4b2430085b50d76375c6ea93b0a59318042da86bb0d7246f487052b786d6058a73dd2b71cf54b0672b81111c8139ee01e85a7070a2a1c1c687fb0a2205dc73d86010bde3b9295bc03d0b4e0e1454392ad871a1ff4954c77b06d63a2e91e807e930714644c14e7b8b5e16d42cb8e7b0d763a2a953c36b254704bc0b1527984c649e2924c045249149ee125824d0639408e7858631204536ae09884691b56138293ccd8d130d493e2f88595249d49260989248a32b045c8ca51858a6e46143fd87af230645fe67a917f26c1351e29b8d472309493e35d811d1269465603f87790fc2460416081ed26760bca677c5f119dd3cc60ed8f3092fb018c44f4177a42a46541d791e706ea00f4921852f076e0ecc03b816324be06ec0e281cd021e01fc3bc87710eea1ebc8b391a3071e113c24a924f201e32cc0bb805b001e053c0a1911712fa3ec2927c03d071e113c24a8077039a07140dd934724ee493c9b0817b1e2e10fc12a80791356417a927cd4b202e3c0c02d887502863dba8cad215075e479c1ba85a7070a490c54391950bda0edc1d98ecf1d7a165493b81631c82043c47b51958b4e0e1490a83af23ce490c543854b232a0edc03b822316da17bc7675195875e479c9218375007a0edc7368163021e01fc3bc87af2329490e1d79231839201da917c6850d0e1d5290dc59720c9485601e852f071a1ff43bd807f021e4db28f4c12902c5479e30d8434a3ab44cc3188f58a3a716542f985b0a2d304642519168a34f048ca1d415da6fe05728cac23d03764d8474051918b2e3a028c0c2c1022e5224971517f837651ea219c3e307b610ca8acc03d023e115c43991590b191f2623387c8a023416467a9010a2b30f543bb91870eea468c954512d807a1374271844f021e1efa70dc3b3225904ae131812a9c230fe49174d2b80fe14ac98b441f822241a4971429d9c2234ac14e90a3083e3c94034852f22b245d4a1188850282386c7c55175875e51a28acc03d22ea41e4993441f9c2234ac14e90a3084201a48ac83af083e27348508139028245f68a68f8aa2b314bc01e838d0ffa4564995516d8b2a17bc8c75137816a058c52b91db017e2a82708c29d1a56428c89b8fe922da3c9484985371c22494a8b6d093007a0ecc6cb87fd0ef645b403f51379a560a748499137214545d60879175213e04640918f8b28aa01e28baccc7101e01e408b8f8aa2db18c484f810f22b2044408e83d907ca3e2c03c84e30282042417f815ea2b318c4088909f227f2bdc7c551378a5e0174023806f1c2306ec70890a4a1ef18c479250ef8a5e3842876c03d21c701fc3ba91a31b0f00f42978d869c2300f42f783b30fd5328e0948ca289c311a42704d5f82be0cec17f87f099db04c4270815d098a032a5f7c129095e20a253ac4691c2113ee08f86b912690a76695931d09f649dc1e0906f110a04e40a08a75029601dc210805d075206b41c2854b039e0a7415d82b7056618848a786470e1a14bc3028c7518e230945f78b6d0e3a0cc432d868f03d6220c16c94b894eb44dc7ab914d1f7d13ee27d8d2b007a29d483783af21c633b46af8e1ca1c7357c70f4a759a5613ec302862100ba00f41c2854b0a5e2db453a81eb05b2438c1d7946921ae45cc42b885d23461dec1c7807f017a43a61d98f48a1c714bc302803d071a284c3fd87fd0b2a14443d7877b203616d403f81bd02f6198415080bb04b235568ee80e699db01748378047193a0ebc03781c3124e02340f6803d19d913ee6959119263a44dc2068e191c2e01741bc8621227a35542aa85fb008e3274037915f0386249c0468ad303da44f427d9062a1b7059c9ae50d98496033286bc3b3223506d60da855ea1ab00241d04487890e4f8a695c3b71a554346338854ea15f11a424e4db7826613826d1c36f290934ae6db8d2b078241bc1c2854b0a5e07945a44d2b9b6e027498e8d2b1b4600f41c2854b0a5e1884301838d23462074216803d071a1ff43bd8b6d142601fc0f58595021e42c40b1851706de42e26d1cdb7013a017401e804700de06ec0e186210c06157c86890af1b7a368c2aa852f10a143466dd8af31c4e367a857c05d193a011c03781c3124e00f4a0487fd0ef649ec0ad4db7813a0e146db83c120de3fbc310854b216a14d42fc8c3e9b6f4c7404e803d1b6e42d47f79099215e101c1c286210a9614d468b88cf0aaa17e463687f30abe15643ff82910c8e0e7438684f318e940ee29a83289b6f027484c931d215e101c6da8db700ba0de40238c9d00de18840e1915f216a15542fc8927011a2b4c0f690b509f640ea863d1a31a2d42f62cb82c38c060b0a702c4a31c091a8625286a08fcf01a421083a924ea06d43f35083889e4d4a83cc3af20df011c43750698826092270dc37921423fa485284131c35411e160939c9fff1adc190414d829a385470989269f9b01740464fc7825e01e208ac115106e4ad269bc5f31a6d386e25285951c353e8e2898f91a5de49a408a4f778272221208ac4a308ae04542694f3ba12a1554855450d8d161a1c2864ee783e238a62ce81670fc5) (q (ReplayFast.packedGroup 6 0x17c475483d10eea468c1c68a871d0e07241c5844f0ee2459c6708cdd2492391c08e9285189205848f48139196e39721e8cce119ba01fc087811d0246045c7238ed51cba1d841e884af00d627022f8ce8b039217c498b9309013203d47ab8631135644c298bc0f51d1607242f89316a0d70c540664e8b81ea00f41b589ab263e3a2c68b4f1b9e3618c4835531fa04218c49518f08a62f391c31889ab1da9386e70d838c838f015c08d41c1838e070414d524b82860b2465147cba49601e2053c363014e0552163c2c70eb91a7e03183bf0f950c9e099836b03be1b9c193869f00aa0bd290dc28724354bd608e90de9e6f3cdc0918f5ea5a304e496852f18c3248aa972c063077e51a296ed22109394aa608b807ea48704c479891bca4370a1410540fd81fa003c0eb52158532082a8a5c1670f41272625489c8a24700f44f8c12313e2436635e8a4ea17b077c9b24fcf87de1392798d31727613c760548e31824a031a3b0c0450ec1131e263838a9c5f105c252813b27a5386e67b87f29a57094486c45f183b600f41c285f11e62043c6954dd78496093c0ca4d8b8792227a6b2c3c9282d17c602582631e62261c017816b2352033a23cc11705824eb400780f684770db411d40f581ea11e41d785f124ea0174a2c876f011a051c659807711162b5e3458dae8be311e41d780f50b4e0e140fe9323094e152c2af85f10a5e10d4113822b16d615d456b45f181ea11e41d784a703fe07f42f8837500ee497c0e6822b245e022c0a98cb3876e32ca2f8c5a7070a03d423c83af2646152c25385f10a5e187470d85ef16da088c03b4d3789b61bc223cc0f500ba4a1423c4a13808e01ba23cc0f500ba35940469459007a34dc1ba8a13047a07140e6912308f242f48ac4a1381ea01746b2808d028204e401e85ed224614bc1c68a130fe60f542cb91671f0236246c5897128a6494c78e4d3781ea01746b2808d028204e4a2c931d0be200f42978d3720220e34717914b1f9e1fcca2984a522ce494c4b88f669acb03d444e8d6488f300f4891847920c935962f881ed242a00f4297838d0ff6460c8088dd69a6f38946b28d371c6146160938158a0e74c744e681531a660504689841f19e1375e8178cf520e5375608b925c9a6305040a38d3122b246046eb8dd5124d45666c58d89124d449609181171f75448e01e90118b2a14bc2f78a1295ef404457b5045848e048c971501187b21f727a6c37528591ede3db83d299df3f6c8348f688be303d4892841d19de0ebc7da805d28d2129c2f8852f0766448c4568f508be303d4892841d19de0ebc991931d28b207b4253805d28d23ed42ca85f10a5e0ecc8b688532326204c8088c9f115a3d32677d12501ea33bc1e4932299df449407a94590b4e00f41c2854b19de14bc1c687fb0ffa14443bd807f021e180450985b50b2e1aec387904506d64bc411392e499df00f42978ceea24b1c3c07a85a7070a44948ac83af00ba4c74991876f0c3a18042a5852f0e162db463a84a721ae32cc03b86f7038a07341118e1528a14566892803d0a5e0e3467787fb0a22180490d85aea24b0edc303870f01ea169c01e838500ba4c743fb876f0c3a22741e5870b0a9614bc1c68c750ff6468c288881d0b6a1c542164e7b894a045ca1a4d59919205da418c831149d34ce6ab8d5902a5264e1b5899288f3461480d41778a2e10b207ac47901ea39ec1d784350bda4b740bb852f22b234cc70d92771ecd34ce07a8e7b075e10d42f6847902ee4b74297803d0b2a469c2d780f92552217223cc0f51cf60ebc21a85ed25ba05dc2979243228e0ecc8b6912510ae34cc03b8b61102a113c24e81bb0aa611e2921c3af086a17b41fc885f1f6a386c1f28595248616ba456c58d115a10fa96ece7b075e48c473d83af01ea10d42d383850a9617b401e8077046208d40b1810f00fe1de4288852f167e2d7c39785b4a48700f442b885d23461dec1c7942b00fd316662c8c770e6a309a7dcc52f0b6934ce01e885723463ee2698cd311a660a6a8bfd1e103351ec61d7807681eb39ec9218e7b075e05dc01e92dd01ea41948a0901b0b2e14dc03b8601231e06ec3d840f5a5ba39ec1d781770b4e00f41c283790b2a14bc07a861d0a9617bc03b8b6d0b5e06ec117885310ae21748c987ad23461dec8bf817b071e323403f80c124ee3c5a07ac5951cda40747eb84170be207e42d7885310ba1df48c988130ebe1dec9a581d5193e01fc00582bf01ea405c08780891ede04e49d152dd876e39ea00ec025003a01c2969d18709ad4b3e25292cf261d4ab603183aa9cf705dc01e8e7b255a14bc1c687fb0ffa14443bd916d00fe4bd496e809925a54c260e493b8a55b00f429792aca5a307b49f74e7b9cf605dc01e852f071a1fec3fe85110ef645b403f931f261203e409192d11c5e38c498b531f807a14bc1c687fd0ef601fc08787fb0a2245b430085af0b6a165c35b86bb208a076c13188d2a613076c98452f59d564bd4772531798924a12984c263009607249169284a5d704c427052c987f2138a73dc177007a39ec04c92c90a5e0e343fd87fd0a221dec03f916d25d60dac96e8079023a3d6c97ac6010d7616d2978c6010b6a30943978c54a5d714bc01e838d1d171ff43bd8e8aa5cb1adc59f88d30e5247845b752dda5ba03e408e8f66a5bb043c30085b50d6e) (ReplayFast.packedGroup 6 0x1f7413b44d99e163d9c3ac8f6284ef227498e83bb007a09dc1dd87db263a0eec2ce8d171e1a3c147808f071eea372a13bc7fd23461dec40e807f0d5e04642fc8f6102ee3d72036c06d044b05040b0805d02820234047876f045a0894114827b00de1fc400d8ce080db022c44e83bb007a01b47858f391dee375468b406d86524c7402e876f04ee022c44e87f707960eec01e83790f1201b472e807f0ee21dcc3bd881b0d5e13642ce87db9a2e3bea26cc8170492128c7ae406d877600f41bc931d06521fdc1e5808b00ba1dbc13b87890716113c1c6852b0e16227420087db1eae05840b1806d07ca0fbc26c923b044e175a3edcd171e1a3c1c3068dd88f131ff43ed877b0b3a01fc3c48f108fb71fcc3fe91a30ebe1dec40e807f0d5e045c2528f348d5f3bd47758ef88117227498e87f7079601743b783bb070a18c4045836b135604f43ed86af0fbb05048c247dba046450c8a387599a2e1c363068d588d5f0eec318889d263a1fdc01e86af077618c444e931d007a0de42ce8d3302c6043c03f877523463c2209ec6171ac1022e1dd8631113a017409e808b0282023c1ec87dd21c2408c83687591885022e09e83bb065201743b7931d007a09dc386807f0eea468c1c6852b0116023c0468161045a36e2045c3bb0c62227401e870d00fe1dd48d1838d0eb20e2c227852b0ee6206c98e87f7079604e404585ed1eae10b403687db093e0ff2045c14708021fdc194805d0ede4c741dd803d00f60bbc3708c9902c63d3426c81ed03fa022c69881cd19bd32661b88157239a137c24b84ab09151c3608e81111f4104f61dd8631113a1fdc98e803d00ba04f464c8141011e497c1ec87dd0d5f416438686af119d326609e889d263a1fdc194805d0ede0eec01e827715a2044403f87710eea468c1c6838b0a56113c64c83fd0272023c0468db91eae058264cc37907aa345c6774ad19efe3da47c18c991ef509de30b837504ed04f61dd8631113a4c743fb83cb007a01742ce8d130282023c04683d903da1f742fc8d151036218421685e702c20dc41128269045a2cb45318ad101aa0a8427b8339027934563b987b900fe0f4c08e8ff89a27167498e87f707960eec01e83791a2a185c779838d071614ac2278f5702c6043c09b807f0ee21d7c24f816100db100426e86e10b8a185c194805d0ede0eec03d806d011608ac689801f00dd01b602e807b233201b411b4f578c2e1fdc98e805d06e208b41199199011a100c0a38157239a49f424b848b1e6718ec7994d158776017498e803d1a2a023c046925f1de60e342958db99b724b5268ac59d077618c444e832900ba1dbc98e803d06f201ec68a82771de60e341c5852b089e345c69982ef02c613643708f4d03fa022c66f81cd244241cc345849699bf01bc11f801f19bd3d3602e807b233208f4036c3e3039a07140369221128e016c24b4d339ee2107c80f427782c64b6c09b92e1092609da68ac3bb0c62227402e876f263a00f41bc837106ea055c779838d071614ac7848f4d247607f48398d33083e34527a6c44f07b20f9c93e85cf0bf23fe408e91369e130eec68b4ef38ffa468c3bd881d00fe047408880f91f3a3bae28b82729d173d4c6e98ef09cbb3bac08b81231de536e611281609adb141c3aa4d5b9a2e356a6b0c6dd217a06bc96f4d5785ae52b42e84cb78952100465b4d398db61d4a689c40107ea16e48964ce187ca022c0864cdf88020fd42df912c964311a409a84e5098a2c8266dc5f9205508ee0ef86170475310e12a946e969f17e44284b4ba18e1dd2386cfe11df63f5c7ef94391fb1129e0868107024e0b42194c4a700ba51a43b7931d26460eec1c28077037607340e2915f065208ac1118b4d169615ac2b18b4f16921a14335854d010a193c7a64329807a0e141bc808d028e0504545870d19b618f4327854d065233c469c8d611aae2d4468943298a6a2e7461e83291886059c2f0915899b7051c6dc829a8f6f1edc68b4cb78db644b25a8c59d083d2d1e2ca85ef11ed2cee03f916b07a51b4e369946085ff0bfc0854a8b8c7e472a544c1e9046d285e1f283d924fa285c27149c1951629ec27a8a8887770ebc02e876f07760edc1d984a71bfa37fc03b9453039a071411481611b7250b23e5c53511590eee1d7805d28d203d4991926f083a0eec9d781391f6a129c1d990131e9e44847db85f18a6a3812231c463015603220ebc12f0dce138207dc07f23020b043bc8771010e460c8b380f781ee03ec00783d503ad029605280f5070a0f24915930900ee479c2a58231046a2d245a38b3b0a6a40b439a872f169e255c5a840a5814a17c407a803d013201e470b8e190f963d5c4e0811d00fe1dc43ba91672346345c80c9063250a31248f481611ada3efa3e5c09900f203d401e8cb70f9644c403f87710eea459c8d1838b089e418c5058fbf23020b04043929c996f386470b9242938344c43188f569343018c4d047619e1218c481043d187a2045c0918fc487a33e7c08c90de814b17c407a803d070a3aa405287611daa048c03f877523460e349848a86814b03d42f88ea919b6337c01e83851d9a0f443b887750ee6459c3ff91a310360e341c58a870a5a113c74387611daa18c40918e47250a01440318a0b1d863974202801305824a4c1d0839f014a16842b18e0b1afd1d8607a8385007a)))) (q (q (ReplayFast.packedGroup 6 0x163428984a10ef21dc43bb87730ef61ebc28591871036028c2d0859f0b2e134c26a84590eda22241da84c71c161b0c12a8a330d5d0f4e0369053263a443c1e98faf094a4534597813905822b4486243d38fe22bda01bc06d00ba01ec3ac880d1a861f6c6ee837f24ea12e44a38d7103da00dc1e991830ef233f42c68de504a201fc0888dd31a3d1f6e036807b00ba2034327828f073215843ed8045128e0f8c91d8d430c9e18f4125854d0aaa24fc4c58a25044605c448b480d86fa01244a347db80da350c67e806d00ba1f6c9b78de88fb70dec126825100da01743ed8d1f0fef050404783e502191f6e01f8b511ae11d663b087588f13045c9974761808a494ca2992f7045205823acc05d0ede1d64937814711164ee23acc05d0ede4c7403687f711561d843ac8f3d21e217e43c481ed011a04e40a08b348f1301b43fb90012092059c2ce931d21ea1e240e98fa50f720504430925f10191d663fb805d0ede22ac0368761263a0f2c1bd85550eb23c4c77f8f3f1e8616742fc83b509da414403f81ed011a0504776811702323cbc4d58f408eb301b402e876f11561d842aa837b263a1fdc1e5805d0ede22ac03687590bf20ed43ed8fd5200e167443381ed011a04e40a087d490cf4c74036900710da1a848068f6d0282497a3edc05d0ede22ac3fb931d00da26cc0f6808d027205043ea904f1f56059c08883fd00fe128c3bc9107230626ac43382c10fb51f568a68f790b3a13b403f858d023a3ea44d587d493674c740369051209e26cc436925f20a921b637b817710da17a24d9c06d027205044d990511ef11d6698e806d209643fc2ce87590fe22bdc03c904521f92cd687a914d1f492b461b5813302b12b0609c914c915701241e388aa90831e9c42049b387fa04441ea89b2952b45347d844ed88121de43b8877310d21d7c40d84ed0bc528ce2bd81728b1f0ed42c74a1780160ab24d9c07f27a217924b1c92502e224ea46ec6490dd521ae2988b46901b327c87d47898222107c03f837b0ef2460c3c447599e7e43fc87887591f4d1fc61b587dc8fd7059c43347e3894a044c16081670b3a513494647dba07e43047cb90bb0b3a1d623ead0c1229a3e5a0bcc25502f11e2680083d320911d8601d80391dfd1d661bd841e8d5f047412a948700fd19061db83b3201d18761db83b3223113662aa8535169d0f46320854c84f30e0c1ed83ed0baa09e42e943bb808e375a194c5350fd509de021933f07a508968d1838e8117206c3fa8d1680db01b402e910d011505360888f9a827b0f24317408b811601b4a2c81ed077603d402e813d1b163c6c0a687b70ec104f6036841d0d2d022e592806d81164a9c01e83bb01ea4c74036805d01164a1492981cd027a09dc03f822510d60f4213bc7731696206c80c90252042336c7054225811601749429253039a12e409e931d07960114036876f01ea01ec1ba8229233202341f181470282251c97382771c3104f64d58daa81170eec07a889d011601b43b0803d169601fc08792b70279022e4d5806d070a22742a5805d0ede03d40f48af7011646dc7e589b321d641c41608b34811726ac44e806d077603d401e81e915ee022c0b1810f00fe1dd48d1822503da345c7ee8ffd23023dca112c3bb01ea01b444e8d5b046e514c68b8d5c811726ac57b889d00da07a498e87f7079601743b780f5007a0de41b883750c3a08940f681fd09b20ca46c28d5d011634b226cc06d135622740f483750c3a08941148af7077603d401e805d021e055c03f808f0eea0f641f291a3225a345c35b8fdd1ffa46547b9432982b6051c4938a8b0c7a37443758a94844b0dd41b8805d0ede46640468239028e055c0e28a8b142d05367b28631228904f679b811f25e9022e2ce816723021f8c25290e480db01743b7931d070a01b425c928524a607340e2915f011608941b581df135604bc09e87dd24f60564940870b029a387c6ff8d291c1e389437b855502322b02112c08b00da12e492981cd03764c741e5805d250a0eec03c8dab044a406c3099064844b00f41bc82251fae405c8229014844b40ec00581671c56415a045c06d254e01b425c83850652494c0e6931d079601749428dab01160894435827780ba4a1498e83bb007a09dc406807f0eea1dcc8d1881b071a14d48179027098f18340bb4277a4a606ec02e928509724c741dd84c70bf209dc7e98fe11fb6448c7ec427780ba4a1498e83bb007a167426c82771036372c705902889b3494c02e92851ff23dc46a98d51230207b4a2944c7807a40ec68b800b02ce1ff47158ad10ef64aa48204277807a0de43b987f50faa131c03f4225a4a607140e6804500ba1dbc98e861724be48bc96d8927092634aa045d253039a01749428375045208bc11a9199011a4b5413d8d5702ae06bc95d80ca80db22743fb805d0ede4c741dd838500da022c1b581df135604f48ea870b04ee18c45198f491eaa3d6c2aa86f7044909de80a9135225e445437b85350aaa08965b989af16ed022e036889d0fee0eec01e805d00f2022c7818a331e923d6408d838d00161ff481d877b037601fc0378123022e006c745408b844a22741dd803d00f2047403f877523460e3446e931d0fee0f2c1bc8963191a02843d08d3b02ce405a036c89d263a1fdc1e5805d0ede0eec1c2808b00da0dac4d5813d09b2) (ReplayFast.packedGroup 6 0x356e1bd8d809983399c6608cbf08a521de1fb887687870f0c03c8d5b20fa00dc04c8ea69ab70f0c6acc09d00f1355e02480709a770804a2c48f7878a238420c88f69a670f9c2e743c387860804a2c8d58878741f41e18f351a762d3e0268b4e878734cc86090e71aae437408f83c3086a1864872886b26123fea6abc4651aae0f241fc93d51ab3025c7534d579a7641f26a9c48b1aa3255c24d4d3ba18234ce07a92f121c934c61d8942e9a5b006c9524d2b825e0562690c11f2316163268fcd1f2226183c8464d1f8c0a18048484d1b82464cba68acf89012e3952689d45f250e17962f785550b2a103c2f24cff8fe61ffc9e3496d92da4fba67ccd63033133de7c380971ca533be1a5870699c3422404b8eb299bf0ecc3184cdb99aa46b4645ccd51915336666d91ad19aa336266dc7190e421c4c6194c8b8e5a322a66ac7330e3a335266cc7190e2230ba66ac7291911329e1a4805a845308a415b8dcc87532d045bd871716f90a267cb8f2f229a4302100c3c900ee329c14482bb093a126c220941f1f6a10bc1fb8201263a0174a34848b075211d431c93aa84030f2403b8435045606a46478200844b00f4112807e996b0ecc3ae4cad96d62d242b88b6e994f0f2403b8435045606a46478c8d20de0802647c33d06920582646c22b27512d3e1e1846d235504b6257812d09bd27e636d84e292fb122c24b44e1a37a04c44c184c509c125e60d785ce92ef01f499048f780c60ea44fc807290ef0f14a0b48158b2a17d492d47f7828a4f223e8c91325420d5a293c1b10a4e158212dc2a1017e096a3e0c54311c11e9e04b8e9e8983045c08e8e32896b12d42608c1f0e4231a2260c71f0e6e30d225ac7330e621c6461142a58096098c0ce42418b4614a207ec48f09260e9a051d1990692023a02cc42110ed002e3d387c101f9000618e80f509821fdc04c8cc319ca32c4000831d10c6332465a85550145000604c84c119620c7407a8cc3009e0df467284b5191e1fdc120824f0496094465a87d10e1e0dd41dd81c903b6066c65f852b0b5e214c42b885d23261ffc40a877b10c633242c7928b001601440008059275a00d403f82a505c225e2431c3bd12f91fde301831c8fa30c7407a824b04a2330c25a8ceb196232d430387d1197e1aec3fb811d0246329c2388cd48fef0c748df885d0f8224d40028039275a329c160880d19591f4618e85a70c9618f4126824b06d62d3c0ed81330dd20c7a260c31d02da03d42d3864f0c7a180c298854901320064661841f194e012444e8cc906f6101425a84c111ee33540888067195912d62cb8cb4883f01342368d2a863b109c25a8c8d0132107c66e940112e232c44bb87d11a2e329c3fe831d101a1dec65f878919591f4665a8167007a18c429a87d119a9107e25a8c8d007a02741bc803700ba4c743fb8db11a3636ec02e807b051e0a346b482030b3a466420f83e310c633e2579c05d051e0a34579820319330f8c8cc4b2f80d210841d4498382624c624bbc4b5076e3232406c04519b50c76097831c896b222425a809919b912d644483ff1932026425a929f194d12d64448049096a33241de894f11391f463578b2f197d12d64448cb512e232c40b3803b06f610141da8977195a01f403384b5101a335466c80510b1a144c3b993630fa125de4448971196200ec65a824d04960284088807f1c961ddc0289187101a260c65f8255058225da66dc24b04a238c264cc889084e5002646cc8d013a3662646c037188702646614b35808a031a18ec24d04960dac0ef831c965f077c59744b5896a09341288b3497ab07e46b440678252019a5a8c03705392d3e126824b06d6076c18e4b4781ae46c24c1c24d0496077c1b58b2f063e0c7466a86b70dba049c675898319592cd60a2810c965f093412586e702660c923fbc24d04a21fda444c07b11112c863308af79dc6095a568cad103e207d465a4ad199ca07bc6c44aab849a092c10f898d05b626a2552c547033926ce17482df17a905e60b3803f02f1020e09a808292e307741ddc1c90775020e3738082913b093c128837f2521222602e880c907f0b6c8ec883e90db2aac1718aa490cf01146954067895e019a431c045128d200e01e807f0f421dc4007916700251fae34684968fb70b0482547d5a02245b40008cf710a515468af89af0aa206623b0d3d90eb3206c7054225844a1dd2260c11f0072163449a87710ee61d7c40d84c08d2f1b6c20082ef85de4dd42e745a185821faa051c595081e179443088630f72200c97c934a806f227401b406d9bae0774688403780da00dc05192ff1bed028e97f80a28b3f0f1c8cf40a3806e01b498e8deb0146378c1d68ddf081e0dec6a2805d007615542fc83b51ae6167482884ed03da01fc8cc808d07b20f9409c81411a421f543c4811919fe370c6f38b2123790f4e2aa9050814700dc03683ad1bbe516420e8d7303da35142aa840f20a217bc34b8dee806f01b402e807b006e028c4068df28147028c01b805d0ede1d84455931d00da43e48878f47110a04e40a083d28147028c02e876f115512e6252930112e111662cb85310c0650c421640a3806e01b405187611e8d028e0368037014649bc09c931d275e0f4c88740a380da00dc80580a322050f4e8a68fae814701b498e910f080a00fc6f88df520a6059c1e9910b023e)) (q (ReplayFast.packedGroup 6 0x1d9420e847707660e9c98e8e8d278e1ffc4e2441da3ee142220cc3a7263a52621d3c3a708323a349298f1f00ee0ebc1e483c100f234c483b4419874e01dc1e488fe874f0f0c6ca8d93083a011c0e581c3097201e41e488f70272037c4938d031d1a050c20a8f85074e10d4467861520ee1d94840837b1b0e165483a92cf169e3c7a1d3c41501f22fb483b885f00c64b9420c907b1e3e0e9c28a84770a0123de25c807907921074023926f1d1a23dc5f6842920ed2fb68408d870f8641d247bc4b900f20f2420e81c3037636546c984350c2a1d9484088cf20ee43bc83a92fd00be47ca467c3c9086a18543b288f717da41d225cc41d0386072c6ca8d93084e0264746805d124e4204442808d0bf241dc2af855509721fb66a491f289730f0c07c8625292a1fb2214c0632251107620e8429078241da214c42920ea3f8c01d81bb0a6a365c3fd87af26c240c2214c3c7083b37546ab8dd528d23c7c20e80790786101c7f1803b037641d4467907701323a344428b2f283204e40a0855308ee3e1425c84290a6a10ac42848cf883a01e4a4c83c3083a01e46ea94691e3e41d41d888cf0a2e370407c48cf9fc6107403c9075076200ec46790809b7312842898db8883b0f246ea94691e3e3f8c038804920ea14d46ec8e8d275e49bc20e8f8502723ed4702907a9bb33f8c83a85350792376483b885f115a41ea6eccfe320ea14d46d783b303d6152c5a44dd580c6017c030806b1baa122c2208dd10939375624d8dd18576073a6d7cdaf2101370e2df86ee9a63101401c84271b8603e497f931d20ea0f0c318829d098e41ec40d84010ee61fd403f8d310222113c9bb8f849b87109c6e0d2ff263a41d41e18631053a41ec36d8401225a0f9425789cd15823e126dcc11f1b6300e41d88457276d36be6d790750792361a6d7c3c5086a18543e14d8780ae0ecc94588010fea361c3b2809900f20feca0b83c31b5e10d24e4c469139136be2f6861501f2517c2aa880710d238048184bed97da217c83d4beda5ca3c7c29788ac938b1fcc6c3488b80f203d401b80991d3d21060c38d84834f069c01a46ab8d561c1241fc46d093914361bc8246890f00f4091932682f706a4104405b80ee07340e2817b029e052402d8daf111505ee03b850d02c231241b18071090e222a0bac17b000a05d2412cbed05b63082258c56f16090efe1df84b11606159458344b18afe15cc63643bf8b0a15ac2bb8b0085ff0aa432d883e84cf0df42588824827b099c859813d1b62429a09ec13d215a2c9474e813d215a0fe413390b30952106c420909105fe3cb409889c92472113c6b091bd02b60efc19f8477138a142209ec2672166370c6dc8e9d05fe04f47964db9908242446dc87710ffe015c69190b89b7321048488db924cd36fe0a4814f1a0536e613390b305fe3cb408c83e91f29099e17f8f2d04ce49dc84e435787fe0d5a6c5c14113992d66005881684cf099c853839909d20bfc796804507924ee4696946900be2d640668d53a3c212725acc46108de122c910849a84cf099c6c54b4b930611a40988d0f08c6122c8f0849694eb0cfc1bb4267884e0bfc7968dbf1b8201145a58513215a4bfc929898314ea4bac8de84e12122099c0c380ab04d60a7498a9304969742e417f8f2d084e0e64929862510fb457c2fc855518b90bfe17f909110834bfc74e887d0f870f143e188e08a034ad4420850085ff36e48568b4b1f2a04a417f93711d390bfe17f887c96970bfc8538d8b05fe429c1db931d216636e4856811115820174046816102b60cf40998377193a3fcc1ebcb4b265d0bfe1eb82ff216636e46e890ac87af36e442f90ac85ff0bfc6ea916709d236e48568b251d3a0f5c5ac8f9487af36e485683c907f212bc0949377086a138ca24807708ba354a17fcdb9215a0fe4087811d022203e47ca83d7095e0f240b18d2d05fd37566dc90ad0fe6376408e811110be03e47ca909d0f4a37526ecc771008201fa6eacd87216d36e608f8457008236e492e92ee9b730edc1d990a7213a36e49e04dd1879235826e2c05722ad370e9a3909c9b730fec85b8cff8a5e08921dfc3af077e50bc67f909c9b634c746c5c0991d391f0e02491ab08be396c03b92fd010a1f0a6c4c2231b89361615994ac994f06a4653432f856a0cba1afc24b05660a6a1adc35f04ea0d6a6c0c74119dd35ce14f91d9271133b63908c6a99ab33648d68cd5186123de02488f699b31bd466c49f9880227e23eac3b30fa909e61be8278875b11a4676436783b60d9a02cc3ad00b135c61bd93068ccf02a499c425b8cce096a6b0c3f9282d317e30b90bc98b70c7470b4865882621920b7c03f02dd1dfe1ff92cc8ecb1d9403c8d3b0eca01e41e48d61219a4d1c6b090cd0eca01e462f83f921be0fdc8618ea90786025c21a907f0c364c249dc8b61014a43ac07c854b229e1dfc37b851518b6191c3824d619d5235843b2807918be0fdc6b84c5f9d5235843b2807918be505c1e14c5f8eca01e462f93c1219935c66b190c298bf0e64875876500f213a421a861b01f21bdc2aa8d632186238423289af21be14549dd8c5e9ac70ecc0524d61812e41fa3b2d403013a00dc83f454580ba05043b283cc809b013423685449a1313d41e1477f8a6a3ff41d98d09219900360f7841502764a0c259877f001a02226aec37302c5) (q (ReplayFast.packedGroup 6 0x17947048d771b8e1aec0ea806705c10f4e327863d0a9223849f282830c7a480c5738bb90ae62ed2126c1f907a5019e16d8b8a800b00046678623044217b41258d7b03f200146a5803b0746460c8c9877910a6019c1268c5b08e201fc8df8079021e1adc469424d800235ec31185ed199e07e420b8221000a352c8288553051a0a3c105863d0506185c901855513aa0f046fe40678002333c3118d7b0bda08840fc80051a960e8c8c9885323061de43dd91a3082e41442a9803b051a0a3c105863d050608cc118806718b6185c2e192030aaa2b843d48dfd077a2962033c24d0496169c03f91bf03d2043c7ff40058b3a25c40e483bb18b6093c0ed852b00f216bc429919303a6075400282c1234e349c0338e0c88e300ec31182210bda092c12891a71c1a03d40338de11a4e11c408b886b1a09000618e85a704421e643e8800101320ed466447998442310c07a831c8c47088410686231c3a0c742d38c7918f5188e110863d0506186430d92030c461e64023806d078a01da3ccc6450c9e18f42a488628c4708843228b611c0e00dc30c864f0c7a07242a488e11ac637ca110c221051a188c147879889632bec258479984065162311c89d0f32259c65c8623051e0a3410482210bda36ec6da85950c8a2d846cf87c11a261794574858110c2488c2d749678f3232e46dd84170c4608842f68645113a35a44b38d3d008e093c2e18dd692cf36ec8288b610f811e6604b82210c8a2d84311828f051a08246648ad119ca15545748b17037a32c4127852b0b8633742f28861244645ca170c64b0c7a09341258b83171a0b8c1708b971a6e2a62311c2210c8a0a0c1478b61039e011c14682090f3201ac44e89670c461f066dd85551b3d1e663cc828f051a08243e0889d95a236ec5ea8cb88f830a0c14781cf0c8a088431e87c10c3e227454b8b1317422e7c0c58ae2952f2a5c57285711636062c5dc4ae5962e062c5da4a978ace15f45e0489d85b205b4126824b0e9a1d1c3a0831f03162a5c44e856717122e4c5e28bc3175a0a7c3328af6913b2e445dd8bab177a22745c34a97970a2e3c5d28ba31736227614f8b208f83185491089d48f3308843228283051e2d840e7828d041218f454b86150f82488444e879915a227564ea8ae116262e842e18ae38aca2e72570c5670ae22c6c2e18bb893ab2e7c58b8bc10b8615f45da4799851e0a341048dbb197236646cf8d6907661e6244ec283051a088454b861506ee18f4910864b0e0e0a3c0e7864516c2011c104806b113a36ec09e8cb91b3e35a44ea855503f22b8244ec28d051e082456889670c47188c2aa889c92cf259c570c969128d2a5e11083c90c3e08843228283051e2d840e7828d04122a5c0c58ae11b7632e46cf8d690aaa07e458b4ae1831619145688b13162e15c458d874d0e8e31f254bc283051e073c0238a9695bf330c3ea8cc895bb1c4438a8bb08c47025c6724221a8020884147828315e6073a127c0471a5d08863118221049e188256ac24b04a22cd2110c2210c47188c6d342218442188e18e85a70c4108863108e1d0442188c6bd4a599a2e37823e2c24d04962bd4126824b05be0ba457846238c8a169c387828f051a093412581f104062b7456f8ad515d217142e18aed15ce1974171869d0ace15943618ae315d6223c3a68493244e2b8452c922515c90886325828f051a0a0c38386230b4e0c7470e8da71c46080c6bd81f104422b546a581e106ee32fc03c42218bda0a3c14681f128c6080c56a8aef232617143e28aed0e2e088265fc35315c11f4602487d0849f169c18e824f049606ec0de8d4b008e47fc0ca43a588ea0e9263ec24d04960c7c5a18097197d227604b8cc890c70f243d447d18c9e218c3e883e1113931ee04c800101ea0ed466192ed199131e601b8c4491134ffc04e888898ef270c4e78c6f8aca271a62bc3b3058d22265a888891bc121ce2978872988f0dec2088dc4988b2d444448d988e13141c1a680e10e12192424542678a7e099a60dcc1b0e52315a620c38106fa0f6c2718474987b1ad43144ba9960e16b25d3cba717512ece1a0870897532abc55a84c91589114e35a8452867b0cfc19e8fcc974f2e9c5d984cb17512e9e26784cd174d2fb614e8e98822b04ec08a4b4f882a4b3a585c047246a01ca584c3fb131d2b2e7a9809d1e4d0ce627b83392921177e2ef939e951f1c9c38a8aca9097212c5474acd82460e9a55dc0f90786145c03c4ab98e362b3255bcab715721c4455d4af987b60fac26f414d95f2397408f814c960f0f7c7e74b058d0a1a1c3a74b0195fa216c3b24afd8d7a1aec8844afb8e361c9c63d48ff86fe1582425c84b11fe311c2bb8c4495f3047472e47a98f522a4e54985670b0215f45844a93952615c42ba8b0495272c042c48c6e951f2a3c5498c6d0b0631ba549c5710ada31c2547cc41187a15ac61f48ff8af215f463e48f79526159454744b198f231dc38a8c56877f0efc5858c71096231ba467c4cf099a27ba305c60b160e159c57e460b8ad2160462245018a02182c2b785871879182e2808af90ada2c02280c5630af615e457d44b98baa151a1eec3dd083302749f643dda10e026474741ab8c1617d488141a78356069a1d3c3a7263a3a341ee887711fd0f761d3934720ee4c747469075083201e41e4841b1aca10d46d7807707ba) (ReplayFast.packedGroup 6 0x4e403b8d3b024e04bc09981550522073c0238071085246ac028842f06be0cdc68a435f801a0cde8768334801b0d7c006803d12a60cda217c805007a01fc3b887ff073e0ff61fe8fb6873f4f841d9839e87fb449c8a68f4e86bf447c8a68f4a866f4f7495a800f1e2a3d4464a8f22866b33dc0069107229a3d02006c4a307fa3c4c7a18f21001a38f2181c3b30a5e2d2213ac7c3079210d417f874d02c61d043a3848f0d2a479c30a870f01c2000421b86e5003a01dc56b8201084e13a443b841b268e35840a287030902457c68192450a9651a4294826f026e194c16c86990d6a0c0c32f8335066e148442288430f2a224c37e827504fe0cc40768a5c866f297c5938b3d16a602fc6b9433596d22d6c5c08b77152e132479d42ff87921f0c8f384350c2a1c3c07080010dca01dc6968ad70402283c213849d0882507c72d8fb5085e217c23a83db091602d4022946909d205143818507034e4914681835f129635743a8812f060e07ac8da869911360cd45bf8b31168a2ce454b82fe866b1bf419a8337161d226e44c889b0f2a2124073852114bd2a5e58e821516891f0e07083c9086a000403b87c324421274220941f1612217c245805b0c3d217e42f927708e92a4e3728291051a0a54149816123e60d044f68a930c76110496e4a938916507c28749ed892a27b424d4a8586760d140b0470d808e073a372c3e5284911ce36e826303c2510a1c5c1e10ba10ca637385ad08e62ea2088cc6118c61ca460e40fd94b20ca4088838b0e1a11947d38a8506520e2c088810f14b2047403c870d0dce36dc227840109c60fbc1f281511f7a34a469386e508ca3e9c7c58fc108262a5c7d8806307822c8c07e855725ae173c312943d15261d4254bcfc10bf60ecc2aa942f0ff621a46498f7c952727e4256815106de0572542cf8b053a29ee04b8e568e1b0474194838b00f226ac52c438b94b2044408e838b006e02644d58e5087170e2c52c83290222026404e8e4f16a211947c3438b94b2044401c811d021e026404e8e4f074e1b9c2328f87263a3e3c20383b71b6e058c227836f07161c3409e4a59823e0ca408889679f7602747c6803701323962194c111023e02d4087832912ce05324eac861193d259e69d81631cb20dac04b8f8c8653043c1fc83c902b62c946b2898f00ee058c21a83e5067e4b240f98d50837b06f4194476b8a6a2142372c76b0dca1174369495f8576126a2ddc5bb0b8e0fd244fc31f16860e9a44ec6e7175121ae83580c890c70ac415b819a905b17ec71348138dc617523fcc55512d10a960f082a48fa30ecc3dd46d58d921b5431447c58afe273a371c6d10dc618a23e0c67504d91e3e05084a308ae4bbc3f987f922ce1e3c8c3928e859f29ec1678a848f77165c92c42c3876e0b0a3dbc3c700b51ece3a187068f53028c101447387de11cc9924799a46610b23c2c55503e24142327c52b25e5134625092ab0d72145426888588c8b018c1e0889e8c47165c92d45e58a5600f470d4589a41252822a9c2b924050d261a492b288ff13cc49e83f708fd12c633082e904ad034615a866f01a2520223ec25b23ba03ba238c049034e267221cc669063617248678546883f1e443cb8827101611f41dc8439070a11d21fbc82d11350f4e3379482878b040416743bb8cde0ad413740e381c64fe21a8c30d0e920dda075d1df01d50c1e183924c85c31aac90e85d4851f16742078816849f165420b881680e7093c14683bb051e019c01b820b00e60b840ea80010c9e18f42a6864506a20c746678d4b1af607e429a8bb7176a15b43db435186a20b821ddc3bb05c301cc17043bb86a20c740398e1c86a303d403342e180ce00dc0ea8c431bc1093e0ea806712e207240238d1083ab019c0b7c41f006e05bc63d831c82df01cc97e8051009210a41e38077037648c42328d051c1a352c6fe811f06f60754693816f044f0dac110c12702c505be2328e0d023e00e403c932f04aa1de43b887750f5e1e340b98175001e14ac0b7844f11e107566828d4b1bfa02841bd8e4b1af5068e249875680cf019c039c0012455019e6d3831d0b4e019a036ccd919b630da033cc45280100061108037000100164af82ac8003188c110864f0c9618f41468283000a186430d86450e0e480c5b0800107761524470806700da4f945b58b7316de178438e8b15045a2cfa033ce031ac62012000c005044219145b082830c7a186c901828d0c961c1c30c8623044e08cc0008cdd1c5a380c2aa806703f2360a033cb93178a1c745e04001844208c4002864516c20a0c31e861b2406186431185ed0c9e019c000854911c24f9403986b70b6a214c3ff8a9315be517c0fc8d7680e7088400280010c3218f4327854911c24f94311861b0c8a2d8403682330506480c146864b0e0e31642588c1a80db38243ea8df88003019c3118595044208c411980050c8a2d84141863d0c36480c30c8001041a17b4325816d008e076c127806d0dd614ac1e2807300a216bc42987ff05c2075435d81a3183230cc2b88c2a83ab192c3288cc103f235ba0d1c7c506a2068c0ea81bf0f661e12170cceb03f2363a0eac6bb013e07e46bb85552516162464140678c46165411082310466089c002864516c2192c30d86190bda18f412583d3008e076c127806d0dd614ac1fb83c5072216bc42991931026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45023ddc4e909151e9e00f8027258d1e3e04b8ed08e1b003404e820d0c4a0dfc1c18559223a20b48a0470382261c0a26bd18909ad1c0e020878e8dcb19c42a3426787fe099a34fc86d05b60ba4553465f823a4cba32dc63b11b90946023842881630944058943e82ef101c0bb44c7880e131a30ac60d0279182e52c89008afb15f43058b690e322d922c3c58715b615b456c45878b0e15d45ba460b8e3e1cc45bf457d96f22df438d8b628aaf0a9c8e7835c8a53033443594808a4f15340ee85468a0f182c61f8b030aea31b2259c22f00ed129e00c84a70af215dc4f144a793be15f451f448580c606dc2b0448186f2205a23fc40f251111be35186690e761baa22ec4f31126209ca48827f27e5114e26d92ba886f02fc17f44358d521bc2217c66b0a8d107e4b9872912dd107632b93870d1e09fc90540ad80fa017c056441ba3b20d6a201c6570e4e1a3a1fecf250262427a1fdc7490aa50a2606b828887f3172491f439f81ae11f2183c101068a0c1a1afc66504ad0cde18b8840866b0854196835c860719b42a942ff854252f2169c0c1017a22a2144c65b090909d6158830906ed09160d7937e84030ffc1c841f38a4e15841c1803483df4424298900481bf1d7c2518f8e801b037c1e48077001a467421a8161046a2b5c0008245152649140388047039e0a5c97e815b07f62c2430a941713da0ddc245830f062618ec326854d0805037e1e48077001a467421a8161046a2b5c0008245152649140388047039e06b40f792fd28d2056c1008d3b0a9620140f280df02660dbc185831313da0a24247827503e50a26402854b195a09d65438535012e3fba0f7c3c915ae01dc006919d086a00041228a93248a4bf40f74245879210d403b800d02c208d48ce855683df169c0f741f396aa2dc45af8a6116522c5456784c9017e021c72141ef879210d403b800d1526457c0f780df879234b421a86e5001a05840ad8077233a08d456b8001248a51a406f8071008e10dc00e813723360ddc8db83f90e961d3435a84dd0a96126c22084670a52194a0f7c07702c208d41b7861e81bf4f2409384a706ee192431b874d08ea1272006c3c9086a1b9403b8d3b027207cc34f849512be126c4f6844f0cda1d1c3a6861523ce058c08782ff01be09d4122800d039e0a440aa8129024e04040f58cff085d00360f98275048a0f2403b895f086a126c4f691e701be1b9417f874d02c6043c34f915f0e8e125433691f70272000421b801d15ae34ec6818a8502861ad40f785290ca611742308335001a0d7c144400d879201dc21a81f313da126c8f3874d0dca0bfc24a800115ae10dc8fb874712be037c6818a850d6a19b434f915f003a07bc294865308c2117413a814302c634ec09c8245021e17b400684b285131f541d98ef71f263e0402087ba83df0f2421a800100ee07cc4af849b13da479c06f8ad71a062a140a18275048a1b9417f874d02c6043c3a38495089e1a7c09c8d3b0a5606340c5831f168608940f78e11051109d61e48077086a27b48f3849b0e8e47dc4af8495000210dc3728d2d15ae283c1be804911c24bf422f81a7248a073c5428452848b0f2403b81f312be10d424d89ed23ce037c34f915f0c2a1d343a384950cda000421b801d15ae0b4c3b2824504ea14a4542854b031606345a140df852e1c3406f42d3879201dc21a81f30dca0b4c17fc41b08390b4e1e4843500ee07cc4f68615100a1a7c24d874d02c6043c093812f007a1254227813900fe1dd48d1942f07660ff2122c3c9086a01dc0f9869f13da457c8f386150e1e126c3a68747092a19b48fb895f000210dc3728ad70402109c3b28275150a053c35a865325961174230854704da0b4c12282ff05b60a7c6048c11180e29ac029839b01ae107a17fcc271832159c615424597ca2f5c5f98b8b17d229a415382450d02069410a889085a70b4c17f82df17be2f6c2b38be085ff2f3c5e68bcb17a2299c5ec8bd30736035c23f42d385c60ba46028bfd18022e345fd85e109e6452213ac16300ee340c8e181eb078a2d0a0f9c0e104ea18ec31c81f3079210d4000807700b60c0c24541f387922b5c03b8435000209d431d82d301c2507c5848639066e0bfc0f9848b0a0e187c3488da283e703841e48435000201dc69d8b61268e45540f982b704410cde14891fc85ff09d41e480770c720bfc181d14f16c10bfe07082750c76507c58483c915ae01dc21a800105a6396c2a581e51f6a18e4245855d028a187c348849d08de053409b88f715190b4e07080471a0610a40a7848a84eb038409c83c9086a17b43728d3b0f8618548f382ff0d2a123c3a3874d02c6043c13a83370cbe1c0c24586490c9a0b4c422854703ce0e7c217803d00fe1de428883030902463a217c10f03de04941368b430f4e227a0f7c1ef06f633dc670842f081e104475c41ef9f4a412487a90f321f242ec008841303dd0e7e1cf8804908b01248d54703879201dc2abcb610852453c2ab870c873f00f43b28163021e123c07084770916192416981e7168601fc1e987790ee2282ca3491830ffe01441cf8fb72132416c823912a8cbf0fe426e44b39dde3ecc7d28873090316542cb905c885f128c0f79033207e35e482941ef894650d425983a703de3a7a19bc2750f860f2421a82ff0e9a058c087848f0d2a479c30a80e108ee) (ReplayFast.packedGroup 6 0x1bbc18d86a302361c8c4a848d7845209e408d88d715ce2ba447488df0e5e1c8c47688ef0cd21a8c3744ae98452235c574811a95d7128c6904ae78452235c08d8ae711d22ba639a88de95cf08a446b8ae304f2046c1c183810d0a237c39b872311ca23bc572c0010da611ba571c3eb07b6138a549c71b1481245e1f5866d1881205e019801f0ce2205a349c5ab1275139606a847c845309e408d83eb006208a42728a9306d6189c572891706120bec188810b07d64b241be801f00621a4c47688e90e4e237a48bc11b0452139413c8a93122e25241c1837f15ce15741328ae295cf0e0c1be893f14be2cdc8e34ae5861e0c4c48b4ae3921215fc49d4a9395262514114827906fa0dac68f4a9389ca08a408d831111b9158600f8031018d1396114827902360fac1ed837d003e00c48f08553057247343368561061e0bec272810b019e182c549843315c62392549c56104f208cc51ec00d0c4d15868f085530cd600cc00f819d0572473413c811b06fa253449d8561128a10cc57145618aa619b415c91cd04f2046c1f583db06fa201435c84dd03dd08a611482790f8608d430f4229823609e41be82290c0217dc888422984522514117856090830264880456187060dfc4208559146d08a613c837d1a3e046c00f802707c615845498a450dde4e641ee8a3d045201ba549c37d07c61aec57e908d2732519a2b0c27906fa347c1c1837f12a615842ec8a3690832a4c4208a290cd6154a571c6010c1a4402570c91d13ce1604518426587060df4019801f0a96151c132819495bf2b7c5708a210e222872570c71b0e4e295256fca4d14a21c5450c4ad98ce611d23edc0790fb63e9a568cad114aa1c8c50e4ad18e5e1c5c5104acf91ee2a9e526873514392a6648887370e4624649c8891e952f294438b8a4c92b3256410f896a950b0c746f04a618e4e26fa47bc72911ed28f60138c98944b0d2c6e4427994c209e24a9c287234124561c1837f147a157448f489187060dfc4e3855d1219217e0dd87c28b0b0e0c1bf8a250aba2452211c01f07060dfc2ae858484f309e408d837d0846183c2fb908e8e0f28e42bb8a248d27031c305442388460e0c00f802706fe28dc2ae806e884729842118693150a046c13c87070c1e27b2383ca6108461a4c4208279145229044e582b710be046c1f683db06fa1754522818b0e2206bc0e78a4905221c1a42fc5c912892106420895314811a4e31e88910572272c2b7890c8847298408d885f0d0a4784141863d11221a4c2118a93152e15bc39689150b92247254bca9314521724522872f14292a4e2b185691231217e530885f150b15942b18a4090bf0d3c13c811b150a217a448c2bb0c79217e1be8381148221dc516860f112217246cc8d9b10bd2a1608d87330e6a2852535c6870d4618a2534cd59074d299e518872f141912c614f84b094c309e4006862494bf25242b2893a94bb02fc77f49ed86fa0dfc84785552109245e4a6894911c31c9c49b4619922e24722ecc37d06fe42ec2aa90c48a4f0e0c1be8033003e1764335854c84f309e41bf83830ab2046c2938619046617144e38a3b0e5e284230cc37f0706156449f852784f2186429347c3803e1616013806e8a4f00dc4f14279841a01cc1bf83830ab20fb41ed82790ba6173c2938585145215942b48a41137a24622c2c5630b0a15ac4de8a2c8a4f0fb41ed820d00e609e42e985cf07060dfc2ac8a37144a16142bb89bd147109e61f683db0236149c2ea89ed0f86238413c49ed86fe0e0c2ac837d1bbe37dc2aa85f7146d09e608d852704f227b451fc033003e4784507c085032927b608d889b0a4f0dfc1c1855906fa149c2e4866b10ee08bc2c28a41146e254e2b9891888470f6c1c1837d0702108c2a693128c7b0fb41ed91cd240619ac2e74283850618f490148e187da0f6c1c1802d07c62744351920e8f87046c1be87c31bee0df41bf8ddf0d0e1a143448555147228f438e836b138d1f0e0ef811b07da0f6c1c1837d004e0f8c1bf87c30002186437185590bae23842a6866b12a608ac11a91991202278e1be837f13c6155487880991d5d278e1be910313bf026475c4901920228ea4a9c1df07da0f6c3e180010dc6175c1be83830a9a19ac1bf8559129224fc2b9890891c3077c3e180010dc600cc00f81c90bb2238248bc90d0e52246a480ca390e52271a470c37f070615644708a3b149a15cc48e48e186fe0e0c2ac811b11c20dac4e788f78e5e2862470c11b0e520dac4e3857312191f0e10680730f8521de43b8a4514821ca44e548dd91ba286450e87251429237646e8a450e62293246ec72b0e4e290244fc9850e46265a44dc951128a1c644a4489191221c843998a509123275c38c89ce90ef21dc4e98725139d21de399872d149921ce3998a1890db04647cb485f84f21a8ca1f4845858203da416c01f004e01c22c2c38306fa211448b857b0b0a28944168a38908b0e0c1be856b0ade158c48d882d122921062b5856f123520b63358526902f19d40cd4813813a04f23d3c92d0e1b0b6c4924173801e05ca26cc8a5119602ec492411b8e1a04f408d837d006e3aec00680992209046e08d87a70e1a04f400f802706fe00f403780370376072404c8ee51d8e136473b47c387da0f6c0ef881282370034386813d06fe44740138037250a3b4480e80570236)) (q (ReplayFast.packedGroup 6 0x18a4339867509be033c4fb89910996066e0608f40832306440f7825702da07a4114827902360e0c1be819b0a8e18dc33885731322293454b829f0962108c67787cd1202107c3da81bf0c32062c4a441bf834a083c0df457384f20df408d81ef0452066c1c185470ce207a412b8729129a062c21186190ae624020cdc19103de095c0f4811b0066007c0cd88730e6a0e0c1bf855d12361b92439c19104ae00cc00f819d033607bc0f488d704f2046c439831b143216c411881e690e707bc4394859959e046a0c8c1ef03d2235c11482790236189c42c861903221ca4211890110ee15a4516487787060df45134191823607bc114827911ae07a431388590c32095c52688ef032215fc518485984f2046c0f788d703d2189c12b818710ee25320f7c25704f200cc00f81ef0ccb45fc217c38306fa10ba18ac9190e6e1c8451041efa3c2046c0f781e9037623dc12b83150f8e21620f7c1ef07d60f6c4ab8aa6862b00cc00f8a0f0339095e0f788d704ae0c54a40813507750c5612b81e911ae08a413c811b062a1ca431386651299189e08d8319123d0c5612b88d7062a189a48fc675240a224218ac3151291189e12b81ef11ae1f0c098944684af189c12b887382362b3c0f442578c4e07a408d82570c9716c44398a148b631cdc39a8a4084af046c0f4862711ae07bc448868709b6095c13c838307020004369891f0e6a26444b181710c9616c44a4496391220f6c1be8ff505b626b49bb9152923f286448f857f1221247e1c1837f0aba246e2b28a1091232244510871d1431224639a872314a1192e48887351235189e0f482790236189c334864b112211bc91089110e46247a47bc1e9023626f447b491994921c8c50a48f792321cdc48848918d0a07bc1c183810faf0a0c369464b8c4e19a446b81ef04ae14ac0f4827902360df43eb864b1a861bac18d89628faf19a4342838306fa0e04369862908de1aa444f81711fea0b6c4cf87c58e4626d2313c2570a561f143eb8ae10c4e07ba3ebc1ef07d60f6c24984dc8f8b095c0f783eb07b61f1426e85690b02108c24989dc8f8f1cbc3968a148f8b07a408d872f03de2444313c3eb07b62a9a12bc1e903de09e408d825707060df431390d10dcb283439a8a2c8c4f0e0c1c086850f8e283439b872314522b9451a425783d2046c533827906fa152a0f4c27906fa095c2a5822907060dfc4e186e50c4e274c0f4890d0aba255c63b41e98452270c31389d306fa1b94000825703de235c1c1838103d20c6c52e86d312c635120f4c2290f8a0df412b82290c4e274c4df87d712f605c47fa82790cd21bac354899903d21e9a3ebc22904f2046c33a94810dd6273c351871b13ad189e3728229125a189c4e787d7147d189e114827906fa1b94402892d02361aec12b81ef11ae0f6c1f18891121a08c44c78626912304cc1be8ff5290205c44bd46e591ae08a413c811b13961b944e9822911211b964df871f0e62275c4e7826508dd095e46b803304ae007c3728cf9045207bc1f583db14ba067418d88f7139e2a9e910866d09b9297618a892c8dcb08a412b89c3125a1b944e788f7030e28fe2bf890c91ef270c1c18033003e0dfc0cd855d18dd1b96372825703de0fac1ed8033003e1374336832f2442066a448c11b13961cac4df46e584ae08a44e18033003e1b944e789bd22fd1b96114857b884631ba12bc1ef04f20e0c1be86e504f20df41f583db070646a426e41ef91ae095c11481ef13a609e43778265863624b20f7c22904f2046c1be82650a96270c0f786b9100a272c2b1857b11210996132811b045229844e7426586fa09e41c1842f023609e41be8265160247841148033003e270c67c819d037608c444886270ace0f244db4265823609e41be8b0123c208a44e5827906fa00cc00f8d1f03b628fc0ce42578236095c396872f142a235c1be811b04f2095c5808265062a23dc52e81db025e1cb4019801f004e0f8c40286b9209a3d046709261233214ac0cd82bb244206a48f8862691ef23dc08d4a5d82361cbc3968a1504f21f1c08d872f06fa201435c81ef14191f5e13c82311479099608d872d04f20df41328a5d0f8e251440286b9200a14c449d426586fa046c13c8b010066007c3eb826519f11f5e019801f14ba02143eb4a5d823621de394894884af235c12b887704f21bbc18d811b1213252439a893690ef095c43b48ef84f20e0c1be8033003e0664513819490ef2a9c08d466590ee1f0c18a85b1846207aa12bc8d704ae16c442c8665062a5202332c859132a199491082790f8e28c41be801f006219b44fd88c511de14a405f85311e8919964ca82790f8e28c4332891d02e20df41c088c511de123c3368475140e02d406b8e6091df23141be801f006227ec2948a5c8f8f0e0c1be87c690b309e41c1837d085e00cc00f91e10336287408d87370e46291452a9221046218dc3368d8112e627ec4ca837d003e00c446280cd017e085479047d7a3c206723e3c66b0a9d16c64a6825791ae09e408d86ef0cd21ba4354831b11de2b9c574893b06320c6c492872106320c6c019801f0cd22b9c0ce82d906fa0a7c3328aed128a24a44ab890912c640147ea82570b2e1f1c2d887d710b2338c8c393da95db0df4402894495d3235c13c86ef063619a437486a312a12b9e1c1837d0a8d23be33482790dd2) (ReplayFast.packedGroup 6 0x13e027877e83730f1c4bb419b8bda322a0ccc97115e5052608b8802821717e42c74107876e435a072c38306fe1572068c10723c203bc08380d1137e25ec08d872b13960b244e18191115e03944dc8387136e12444dd8535073d039616489c30cda124c91089b70b022432068c10701d60fac1c083e306fe0344149828d06820cfc19d81e906c228844da89070a1e19bc245899714120b8c68440d181a2041c15c83770292007c01880e502160c3c13a80c7061e041c48b82fb02920b640688191147a169c0f081990336234446a88db0cc21a7426486c7111e489c21b88a0833713341bf82291e963c1478c93571e4d066648b82c90322283446f89ef04f2233c1c38acb079227620a4c3eb07b6326a085c1070592064401383e30216043c0ab830b025e023c49b892512762294479866101aa052449880bf09920e1c1bf803d00fe1dc43ff845b1c864f1c7a5414986fa0e043368474821703ac083810b23c20c92085c03112a2095c17340e581ca046c49b872b12890396068810705720ddc1f583db061e09d42718561122e0ae40c8811b0aa618f433580e50e5623940cd8a29119e14bc7af40e5942a237c13c8a0d119e16ac7af40d1823603ac06880e506c6041c3d986370aa503ce1f583e3029203ca072ca490e562882068c20d00e60dac1b1810705721a1407583eb07b600cc00f802700620b24119822d046a0664068810b02ae254421190d30372043414d80e5091e033426e813682170fac1ed801f0062138c988810b21a62542085c3eb0062042c0a688ca820f046c083828903dd0a8e11a87c28513007c01388dd046a01ba0f7c11b03de1c9c07789be820f046c0f7872701de041c4df42118cfa0abc0768791104e4de43e94107823607bc39383eb004e0f8c018810705122b7c46e88df02ae23f4047810d040a267c4b080870422393c73c82c1126e0c3c1d34211842224dc488830f23350a2608d8adf11be0bf48694107823607bc39383eb0062043c15182d315be26141768289020e0b9a169c33b05620be41bb42a3823607bc393899f05a6046c56f82e5023607bc393834104ea2614931828985460dfc38488b7051227fa169c11b11c207be07580ef139e29441a082d303de09d44a441ef81de273c08d81ef11b90b4e07789cf01d6294408d801f004e237416982d9083d0b4e08d80ef139e03ac528899111ba007c01382d311820bfc05d88e9060a107e8cd806e860b0c3c4a442e78682485a169c8c101d629441bf82d301aa035c481870914090b4e3e787691322090e15080ec81d7046c37a80eb15bd07be119894883d30fb41f58295067630f2075c11b01d607a43898715142907a6522871f143903ae0f481ef092623142488a1d23c227ec503899509e6035c05f82a101d6213a0f7c2c903d20b9c4f341e98592046c38a8a0d0d36046c38a867f032219744168493116e12448f089ef13fe261421d82430a6a14b4319825a81df046c1a780ef0dea07ba077c85905a60dfc077808523c60b2448e8a3b0ade2912077c11b03d20b4c52a842314761a048f0899504860a7c17389e7092627ec1829221092218dc50388c51b02035c4b980ef065a06948b74305946215a448e42e7946206441d7838713f619b49108ae085a7046c397885905ce2b440f48cef0c6e488416942e790b20b9c08d872f07060dfc56889610e120cb44ff8683060a4784910855d130a19b45088243053e27bc0d288b701ae50a2182c11b05a607a2173c85902361cbc0f4896111fa0b9c169c305141a0b2616482d2860b2444211856914210b9e196811b0e5e0e0c1bf91e1244215744c2866d1422090c14f89ef0d02069445b922501aa45c2169c0850a4d0b262e1842e84f3261406089ee84530b4c4bf80bb1161066e4fa80c11319064608d8229033606440f7cad113ae274c38a89be837f0c544eb871f1395064616481bf0d0a0e0c1c087d7037e19a40f78191021e09e41f5837d00621bac354810b01fa3cbc08b8eec859306fc33481ef0322043c13c83ed07b60df41f186ef0dd2487c30541ef860a107a0cdc1bf23c20644087801f0062031c11482c903de25ec4e981bf0322043c13c811b07060df41c08ae316020c848e2866d1372133c0cd42c9837e0644087827902360df400f86690d4629ac374824b000237b4599807319fa182417341ef83de06440878305003e00c40638ae304f2046c1be872d059220147a282e7931a02ec45f42c983220bac1be82c910b507be0c8810f060a007c01880c704520f6c1be88c5132a02ec1738f2f064223d4180923903dd0c168f081be83d31f1c5228737143906fe08d8305159e0c140c881e9037e046a0f4c305099612c40f444cb90b20c16114811b139e132c11489cf0b6209e408d830514d619c42bd89c2896312c420f45b1823608a42b9c89124d5132e53089d2896308a408d824b0cea29ac25889d70e3626fa258c24b0cea29ac448441f8322043c2b0430586fa00046f689cb041f182403941e982360e0c1be83810e6a1c7439981e90ce611d44488a150d0e1a8c00087c883d307a410742c98322043c1f5803103de042c12bc30111e9083e0c8837d0c1609e43778191021e0fac018810b05920c14180938512a107be1be860a83d306440878af8837f043c1f583db06fa007c018889114321a1c35185b10002))) (q (q (ReplayFast.packedGroup 6 0x3ac387825913a60cc413f8a4d0d0a124c3488a1d13f6231432984f301ae1a6442783f70df909fe52a80eb0d1a1d4212cc0a314aa03ac05e8a070e9a287452688c509e603ac38782af00a6035c3c8879b104e220c23d862b020102f641680a3092212344628a4d13f60abc12c8adf023600a43a888810ed24e840738905017a055c4764259814620b44628491149a0abc24689fb04b21c3c3a2802906a22204a47890484b3028c4168491118a12344fd8259132a0dfc077870923360c2c0ad4259949a19641578a1d017e039c3c9879b23ae220c12c8b1f29460b6456f919b13a503861c0837f01c2122a080c2af0d1d028e05183db07c6263a051c0d107060dfc2ae800104560fb41f5838107c60bfc37a80a3105a09fc3a8816102c60aec24986910922194c28486b5068a040420e80d3052e073c0b682fd116627ac23e8981030e24ca17ec32d05fa24f444c87951056213c45882a700a5107601383e3151605540d4919885fb034438789bf1372132417e88430a390cb634d80d10e1e13cc4df8a11116e0a9c02987911126116c21d896084ff028c17f86f501a21a143a842699d36026485240a3905a08ac01383e304d2028c13acdc9233109a61bf80d10e9a0bfc34d870f0706157411582691422286445b8657055e1a3c43d889308b60cb44b0426986fe03443a682ff0d361c3c1c1855d070209a451c88bd055e100c43d888111261da4076805301a609fc50187bb0df909a6068874d05fe1a6c387822b083a09a413a845b1206107c4b7426981a21d3446082b705fe1a6c11588990f2a039c05a845d04d21954330826f132111760b6845d1322061c4a4445d91321e5444b91d704b60a844fb8053091a2812134c0d10e9a230444c879501ce02d444b882f056e1c3c31085a70d861b0416c84c904d227dc4c8848d0542014c502441d883a0344387838306fa117444c8a532942159445488bb031a19e42a6445d8d36034438782751146116c20f88a688b717849cf441d8d360344387838106fe0abc201887b1102224c3b480ed00a6034c13f86fd272613a42f0848b12ba0cb60d485b285ff034438781bb07020dfc17f874d0e8a29445108915065a231c157840311021da442480ed00a6034c504848d091627f427484c90a390cb62b889e885ff0bfc19689d7083a06a411591fb02c1107600f802700e225d4068870f118e0a9c20e833514a21fa4248879500a62822196c0d10e1e1d04495832d139e22bc32b82af0d1e22043b48053274226ec1a888f8865b0344387841d12de230410a832d054e0d743f4879500a64e84502835112051076068870f0552195c347888111061da48f58335114e107407382eb05d202d449188cd1a32255217fc22b08b60f8c013919903520bfc1f18027233206a405180d100021d4434282bb02a5116e1f180272332023c068870f00020adc3a68745194e29445048657118e0abc06b938c887706a467444378f520812162c69d06560b7c162441f835247ea1fdd21106b90f2674783b11d250d46077838106fe0384669848a86731ea48cc422b8f86072411540ef81de03444e9422b803e1f0c1a8822b07c6009c8cc807107da08c41ed837d075e0f2419c85d7129a034430d893b150e029404c88050a62400a1e4c231046a0e0c1bf855d06fa24fc1e489d3149a03bc2b286170a9628c21e4c3af01a2185c30d80a513c50d463e183ed07b60e0c1be837f0aba0fec1a881c9079228ec3838a39117a1c9422d43c9841a0fb41ed838306fa15ac2b18a4d118228b4068854b0a9a1c3c2ea86550cee19e411789f713220f244e743518f8607243e1841b06a20fec1f683db0b9e0dfc1c1855d0376107c21b43c9854e0f221fdc35106fe0e0c3e1855d07da0f6c51b83fb1482106c2e78a290ace10de01b80a488370fb41ed838306fa0ce4335818b09710fee52280d10e1e0dfc1c187c30aba28dc1f683db06fa159451481c908350d461bf83830f8615741f683db06fa064438781c906a2291451b83fb14821594514841b8a96153445f85d50cf20abc117898d0876272a1fdc37f07061f0c2ae8351146e29140e481910e1e083400f8031067228a42b3865d13c2124c45f89f5128a08bc29489cb07760a9c4c683c985d202fc20d4351806e1f0c0e4837f070615740dd83ed07b60df420f83fb086e15ac2b1845d0672124c2e784b1079210cc1a844b193e622ec1be801f0062088c2948965077617744c480bf1e8d11760c8838307da0f6c1be8a4d145a152c2a682f90baa19e41178991139e0ba42ec44378f860dfc1c1855d0392064438783ed07b60df451d88bd086e1c1c51c845b8a96153415785d50cf208bc4c589c708770ba420e44378f860dfc1c1855d039206ec51d83ed07b60ce42e785850b5610cc1be9101085f10ac508441f8ada160c2bc8a39067216121fdc9dd0ad6158c4f2833913b50f264a6869312890e7e2d5913c86a3210475b434ba1fa026475943398cd60e0c1be854c865f00fc357432595aa3cc2182c0431171013e4b8804e85ff0d2c10142fd8e2a117217dc2b506a10be60ef9474851f0dec14742ed911201ca172c3c7107d0b4e33d832e83371c840cd428d80022aaa144c039249d09e601e838c84eb1c5419c425783163622116c66907f507ee1a08dfa81a31adc06841ef894207ea0f4c03909f5) (ReplayFast.packedGroup 6 0x242449642998e6a2522135c64b137e273c39889ca84cb1c3c101808701460fb41ed86690f86255c04281bf0d461ba43b386ec84970c6c9094219842a086454c890a837f06fc18a89be848703543664233843e2512114c087125907d60438229240224b2074c68d010e028c2b981f514d61cc439a80e88453021c13280a28407021c0b141fba3c215ca0fac087137e028c2b98a1914d61ccc0008a1481d715942a38a0c81d300044e540e58d0a1a1c2b940d5800210cc17640d181461bb407586f0810f021c19f80d502b5021e068836f0322028c188830d003e0354043838306fa0e0401880c7126219cc23a86e701d2153c26c893b01ca14dc6868d0b0da503a6051808701aa007c1868311006624c4339837d0062031c1c084750dce0e0c55240d181d2035404380a301a227bc46d8af903ea27f40fd83770e9610cc4fa842b00f2007c01880c923b608a40918aca83f70dcc15c811b0e3627da0fac1fb0145034606881f481d71b5414c820281a3028c074801f01aa009c01880c700de131415882fb04d6070c1bb80d10e9603aa0fac0a30ce603a400f80d507d60e0c1be8381004e0dfc23a806f00e20adc249855d06ee1d2c4fc91a901d503a61ba82a3023608cc07481f50e3e1c6450c41f595262852074c0e9003e009c0fa4233841a01cc05180e90ce629ac08d801f004e2884524873114a207d6249807081d30834039811b010e028c4f780e913ea1c7c39889fd13ee06663348a6a81d308cc043893081ab028c0ab8313010e07d40cc8a1513de22dc47e84e70ce6136c13a80d5130a02d415080e90f36220c12586ed0d46090c510424b8e1e1d24a508a188487021c4f7811b0e3228642498332833307d405182430332046c38f871b045a29020ccc0270866028c1c1801f06fe1d241ba836500de15740cc4243810e028c121824b09ce19d453589fc8487028c0ab808704861c3c39f8749132e0cd42c48a508487028c1898087048625fc19689968487028c0438313048627d4524832d8d46114a121c11b02ae028c189808708561cc4196879b066a1a8c22988b111f60354121433593fa241c463867304ea035415091e4865b021c051884d065a08b4528432d86261a8c1a0938508a613a44fb851b0cd212f437641f581461d2c08d8313010e07d433986710cd227bc4f989f70e3627f48cd857f121d07d6051874b023600040438a6b03ea09d44f789fd0e3627dc185c9570f8509d61be838109b611d20fac0a30e96009c18980870066007c09892130dde17040fa819d00de028c3a582b7046a48320fac0c5126103961c1838119e233cc369408784ea1f0c185870f010e0cb434680e5014607ec44d831103ce17240fa432d8d1a028c0fd822f1135021e0518087045e26f44a440878146021c1888949137a028a043c0e5014607ec15b802707c637341bb9199067e26f45208a3914a225bc48185db042e021a070c0e1092d0c2e05182750f860cb411a82b70e1e113c019801f068a0cd4185830d06220a6490343458b82187a185c2750f860cb4387844f06160cd600080a314d6255c11a82b70e1e0fac1c083e306fe0ddc149833f0a1e25f2199c02728d10cb605182350e1e00cc00f86350ce219d4185832d24020672196c2350e1e0adc906430b846a000405186e30c3d0bfe52f893e84eb046c1ba80a302361d2c3a4801f004e0d94037837f07061564219811b033303ac051838306fa19c42a3854d03321b5413a82fda82632ec04c8da884eb009c1f1827483330664a0042c5a1261554852427f97da4232134c0991cc908ae01e932681471f0c05181a90456084601383e3086d03ce1959271058903ae07580f283eb03ac0fa8a3681e70bf451b40eb81d61c1a068c38311fd02f614e91008147028c07280f30836034405180bd01ca03cc20d83ed07b6173c1f18027233208ac219821104d225ac4b0896912ca176c215839e84d310cc1f18027233208ac1348a370bc209fa108ca49144208444ba42fd948207d62b28a2881d7158c2b58a2c81a3291451d85631461021e0438e9a817b02f406880eb0e8603ce17e80a301ca03cc21983e3004e4664115827f013a02641bf81f485fb0394051843307c6009c8cc822b05fa069413f42fd814625ac4b7856b12d107d62aa8e90834b069474981f11d0106960fa81a484ff09fc173d0a5055f025c767427f8132027474d426987c6009c8cc822b042e084450885dd04d1096604c8e9a8423085c21580efa14a069474940eb814603bc07541a583f240d2077c959042a085c4e540eb8456028c1f18027233202f421980eb06fe03bc080c0991d2103be05180d10eae0394079822b07da0f6c20d85cf01dd03ce2178a3681df15544f690b50c063492075c37f21263a4c07290a5206a07e43fc40bd814608ac52280bd086625cc522821701ca28ec2ee90a4817b10ac50e40a381462314051882d017a281c0758259149a0e0c1bf855d147608ac07980ef13a61c3c06b8101144a25ca080c2af0d02069410a833523661fa43168a53020103ce0758341056e028c41680bd140e096452680d70d0e000401383e304fe13a49e280f326de0b9c14d892b136206844b98333042109fe3a28d7484b3124c3a089fb118a03bc8f085532336265431b82d9017e2ecc27493a481d7028c05e8a07105a00041c1838114aa)) (q (ReplayFast.packedGroup 6 0x290a074c78d195503961f7864e81c3422c14e8e9681ab027404c8fd1006e398a069c2b3031a0b5a067c01f036206dc01a40c58cd611ac1ca40a38d2a4912043c03901fa01fa019c513211100c601b9084805b0a2c14a83768053520409783ba804f4d4c8d28ca0803f00a40518027003e046c36586d7005a021c1c18381245e03543294029803e046c05180270d961b5c1c18381000200a4329401f810e007c01380a307060e0438780e5018a000436980330ae6273c3518a1f138628fc00f80870e1e028c0628001006615cc1c1802701ca0e0436986a3143e0dfc018403380660316016801f010e10cc4e580d3041e316a019c30b014500b600f8027010e028c1f683db070600b41f186db0dc2046c07480e5139e0a0c4e8401f804e021c05183ed07d60f6c1c18381005a0f8c06280e501d60b641a9807313a2007c26f867314d6194c2b986a905a60b7406781e6803f00b41c183ed004e021c06280e507c60f6c05180eb06a601cc4e880d305b21c3c019801f01c205340b886270ae61a8c50f81e7033905c60518033003e255c332414d81c200b41c183ed004e021c06280e507c60f6c05180eb06a601cc4e882d90e1e0e040f5814d12121e9c33486530d5224a2070c02d07060fb40138087018a03941f183db014603ac1a9807313a2034c16c870f01c20534067857302e208c44a487a721a61cd44cf417181464e440438a88819f00b41c183ed004e021c06280e507c60f6c05180eb06a601cc4e880d305b20e04334846f0ca6227c35482db0f8a033a0a6d4810c4d0386016838307da009c04380c501ca0f8c1ed80a301d60d4c03989d10e1e00cc00f80e1102e29ac332857281c300b41c183ed004e021c06280e507c60f6c05180eb06a601cc4e880d30e1e00cc00f823112ae03843138671033903ae10180c5010e039401380a307da0f6c1c18381005a0f8c07586d301a627440a683a70eca1c3c07a8190829b031404380a3043208544ab85732722258439a896e81d7009c0008073086604cc6ac40c582360314014c02927f5031605180270d961b5c36f838307020f8c329800100e64e64106828d14d100a604380270146136c0b1402790be031401480270f86038600080a314d6021c1c1837d06fe08c44ab855d0ae6046c30b854705fd009e04380a307060dfc3388669004e2434018c55d18ed009e00f8027040601bc07080a30cd20314014823101d600a401380a30cea007c3398031019a18d400080870db204dc93f81c512420582075c299023503860628029014603ac4c280cf0ce219a4506814d01c224420a6c231126d03862bf8a18819f021c4df829f000208340518383070229ac5108331019e194c354899f05b60d543f49227029a038408d857312ae0b244888a0d02e20d7a0a6c5c5126d03ae06280010052021c051867514d6053430b80ea829b031400080a30cea29ac04380e101d707ec08d40e187060df41bf87470a8e156450c891b1419033e1c1837d0d121a140728a111432046c30b80ea818b028c014820d00e6034c08d8087018a033c3aa866901c2272c1c1837d0846151c4e385631385038601480cf041a0df403980d30236021c062838101460e0c91786cd0f3e1aa43aa866901c226a42118547134a158c4d140e1805208341be843300e6034c08d8087018a0e040518383245e1b34070888b0ec9038601480cf041a01cc069811b010e03141c080a3070648bc366879f0d5209d43aa82db03ea00a4067820d00e6034c08d8087018a0e040518383245e1b343cf86990d5209d407088a9054e0d743f28893132e0e0c1bf85df0df625542ed915113150386014820d00e6034c08d8087019e1d541c080a3070648bc3669481004e4a12067c0cf0052083403980d324be046a067c0a300520834039838101a6046c1c18087245e1b3406286a3236a1cec07080a3005208340398a6b0cea19c41c080d302360e0c043922f0d9a031435191b50e76033c00f8031028a4952067c01f0062033c0cc81450299066647288e90aee238a069c087014606fc0cc826a818b021c051922f0da900a604380a306fa009c1f1837f0406043c125811b005210cc91780d3018a169c36a8073150a4ffc01e807f011e05043ba813710ce468c2278cb3285d0316125811b010e00a491780c501a6079c11440d381460e0c1c086dd0485031601484330406028c062831b14d2021c125811b005248bc05180d30daa0a3403941f5931a0f4c45f80b50aad034e0518203018a0c6c0f340c5810e092c08d8029245e10cc10180a307060e0411980730d9a1b541d380c50cea29ac21a875507a604944a28937125210ac068cf8b058240d2062c02904660e04043824b023648bc051838300e61b341d386d50e1a031433484351251031611980870236028c039875514d619c44a489450aee24ea014c24b0236080c05180010e8e1cf40fa82650f8600a406280d104ea2524154835d0fd2294ca50892481a3021c051830702c1031610a892303520842014c087014619d418c82b3018a05843e08307016a09d401480d3042a0a5431f80d1124500a6452894912620a9c1fd802884eb0cc419589b481a708544a48931114a248c6ed81a9191e034c14d42658146099410140c5818a09d20fac0a303ea080a132c31b2401092e101808701461c3c132826b0496) (q (ReplayFast.packedGroup 6 0xd402884d307ba085471c87b100820e343f991a30ffe20741d082c508e23cea12ec0470bae097443f45d783c2011c2e8854124064af4a3245d3842a04f2294c1e10ba214ec13d8573229e14a22d8c1e106d649ca1a0c5b1222a145488b433986824e1209ac0370671020e04181348893006c224454f8e56153a2a6c72d0a9903161e380c486bb14ec1ae44a788022742194c6831afd04d609a8328881717ec3c2428f80c20a3a14cc40b222e105475e40dd85320552067c4a70936212c06e80ce87b7125469a83db019911760f0845c8b8b011c8f085bb9f3201ba146cad7051a05822d8c5190a2e447a2d5cdbf02c1168e6398c250e5231c22cfcabb06a60b8c61788f50e2a30c22c7cacd212916265b48b3d0e2e2d9a2c2c047257d160e0238287038621fa171c35305c5112622480e2820705840b18103026d15fe24983588ae3154c2b840e381c6122a2bdd1e10aa62d0a2bcc13d10261e3a2bbcb970e2a2e622b9c0470597018c1e08074857b1b44165831e84bb072c12e836905791586630856118c515c6042823e8adf43f428a90fe832f478491081968adb15b428a8519214115b68548517213d15ae6328c630e2e30720ecc36b03b1158e00d8ccc8ac31c4463245078a0e01e2171cc0317c60b8c61745578a32145c04c8ed2822304442ab8c670e66308227dc4fb210d149e2ab811115761c9c29345578e5a1cac3928c1e8a9f1cdc38f8c368a9b1c4c3958c2285bf1a7c54e8aa305be2a7a2a3c15b14ea058a294c3c116450e7e04c823d073d0c5601e87be843f2adc5478ab91591085e18a813c842b085c58c82151681085e10f821716210ba6174882518190ba629482e905c62ff2294cbd105be2f72293cbf5190a0b8c609451d8a3a26cc5fb82db182914766168565185105fe0bf8187006a0f842e9451ba24a01e2283c123023a3d4a015c5c7008e483c135802b0329066e25a91af18c21c7460e406d99b201b466a819b0e4a30d220fc535083d12c629a850682430484258443f82323e3a20fc41f087d0fb602283ec8a1f025c7364509812e3902219d0a108663c92283c43f24d206c2280cec9115a390227dc13d213e448c85044e78086137e29a83b719f6131a262c11f0989136e1a6815889b304741eb44d58c2218520b9c255023a05ca269c4d32452424a269c09d0201102e203840b1d81133602483c708be0802265c0b10869012e0258263025e4f9a07dc11701f5131628a84a10961130e7c584c1824e4efa25dc125027d07d60988047095e02a4a2486671a0207d225cc1c9070504fe0548d01008e056c515813f03e912c622b8041276d124625081210f3112368438fe90c2640d2240cfa721fe453479f42b1a10e40d41588f8a87a3045c1eb41d983b2234a158c03d230108f609181191ca107ee31a83d0839b01140928f1d07ee0ac40e6815925a208f201fc16704aa00fc0fd439780a24bf2138c3ff04e219ec29f839681d3095432f832f01d21dd223ec0fd098238ea21ac401025210d223dc6bd28b611c2237c04907fe0f1c86592fd072234b44a781a700be117c23744718a321834216446f9ba2122c24d44698a6a046411544679d92337c720442f876608ac07e842f258111762e6826b23d9116e81b87032065116638e8ac688a70ec4163417382e6030a21dc09d1c9e3a540db8e38886f3d4c7dd914d225d02263be8088836f0ec416381b706de146409e4435895e4aba219c8751f1510be04b8f248857115c7204423807600e4781441fa2f63ab220ec0fd022e3bc220dd2eb130611a436d8d52829b05040a643fb87d23e2a1fbc0a9024a4c421fac12327990fb603e80a9006905c613581710dd90fae280850687c716943e443db8892122a1d6c1c913250e7e08b8e588717098c09793e88713391c08f8ed4870711a4924438188da032a19cc05d06710a9609782a504c636321bfc6e707150df633f86830fdd03ae07584850fb10d7e131812f27d2032c017844f07120a921aec5a31acd07ce0e18926819f033c0f9435587fe167a17dc0371ce904b62008469025a0bea1a8c0371dad044e050811301850d2601b8e70868b00dc737425f84be491219ac131064a46f20eac20d03aa22aa199c1df279d03ce16f80f28663052c7e6432d8246436218ac51721150c3601b8e72861707b47e643078b2e080a17fc0371c690bee4e483ad11b236aa178c6db160a1a5a176d009193d0b7673480371fc90b5e75b803721190b4e00d935a8593095435e82f6856f0edc96142a3878e012415142b38b2e00ec22c820310a621743af877b0553130c03f422980ae08a2151c46d11e201dc696818d019902b61e38d2d1335007e00f80ac853f007c2dd4299803e4ac2147c01f08e10a3600f834881c7007c07141a7803e069a141c01f05e109d600f894684d7007c352418f803e063a132c01f07e9062600f8188806b007c01a424b8b2e33d48f782028487011c95e89868467232413c40af815e50fa114c1f90b3a11fa10cc1f10b3a4bea108d44700ed083e29a84868407180c8ae41fb946605e20fbc4a10f31002e005848083eb340c43f41bf837605d20dec2712902119c24e41b787623e420d8c45709a506b635982d4833f128428984d4833b010c0de419980160a3a0c8c123033d05c631d84ba829b04940fb411b8cf60acc13740eb835a) (ReplayFast.packedGroup 6 0x17f49c041878d561c1490e897882e31004373813303be221c271403582e21c3c1068073003e00d480b912f21fe14d40cb807902460f5c45683b31eaa49dc88b403582e21c3c1068073003e061c01a86f70826065c03c91231d9240542fb905f047316740fc83a3040f40242f34035830e05c4387820d00e644cc891803500f1061e0b8870f041a01cc00f90fd2006065c0ec807882e31c3c1068073003e02640b88eb506923b74769803d047105c604c870f041a01cc00f8187032e05c401e820709be39ba103c03d080e145c250820704730edc15b88c91b95081e7338123076e11ea0b8c09902e20d2c74f81d9807627c20cbc70f041a01cc01ac36b0666525401a819a830f3ae473a8351007a18341db82b71192382a016c02d226505c604c82dc806b077c01a89bd05e905ae92292fc80d703142a94035806a01ac00f8049020710a423740c1830a15aa035c3ff03be0dac2e882e10baa14fc03685a52406478414281d8806b007c01a806b018235d412e8561040a05aa060c03500da1c2c3828291050a191c0d7855b039e0efa035c01f006a4784035810306060c3c065820504ba03042b685570136025c0d28ba71d9103066318beb156a313c26780c11595040e0c2825d020615aa0b5c557013606945e38add1791040e12e82050aae026c0d28bc70e5e15da035d1e10ba206bc33592030aa60a1413e403583be0dac2e881af0e0a01b43358570803f040c00f8578805719a40cb401f808e040c00f803500561b3c37386e10262118c17e8653287e05ac8de88630a8d00ae01a801f0172040c023829500560a944a9806b085208e42af825d030e0a1a035c2a50172011c78e921d050215f46e185cd02e249dc212402b806a007c015818d04c647b492886a70042018c212829e8057007c2e48035008e10a40358425048600aa0b8c17104c900d600f80350dce02e40238103243a10a40cd89530abe0d7410385bf0af9081e1038429084a0bf42534035803e00d411c81cb0172011c081816d257210a412e829523b60a4c1778f3306ee2b6419f8a690626141c08e809d1c710c4e52b8a7d155e139455042ef803e02e490e81e10af90a4e1898f3306ee2b64149897c852b007c90e80b903350a1e5ba8b790aca2db2130c0991d2908e60238207085210942c2845d050d00d601a806b803e171c05c804702060bf41038429084a0a7c135943f088e112c221849900d6063a01ac10304ba007c2e48205008e00d48ed92bd032900d62a0853b003e172405c80470206487417e8215040e10a471c806f084a009411c829f032a12dc18c8a59006902e605c89bd0b8902e602385c9010a47348f080b8833712d40cd82610e6a1c8c6434261833612d4618871b1859097626a83a08473171c135920e836704c44c182610a8d064e093810882070774023820906c607245119215047103e6561871b158d026e8998515227101062fb9102806b2b0c22c8aa8805b448c89c401f8082100400f80350136254c12884250abe0d7401680b309ba03e408183e30b9d040e023818b0b7a01bc010826481f300d40208401003e026c01680b309ba254c128855f06ba0f8c2ea40b388020fbc25684ab287e173a04dc103006b08242bc80410802026c03688e70d0e1c2c96c86ab069a1c1417082930b9e328c32486370c8e064c0c5818305061094031803524a202ca04dc0410802007c342809b084a03e41778685080214ec2a0818b0b7a1e748e0826481f3061420085d10baa15040d980f88137010412e840104f6174444385d50a7615041f985a5013508260ee92728367169416886b1052a132a04dc68523c2488414185630f921132020c04104a2007c0d989530abe0d7404d854307fe0d642e785a505fa4b2a04dc01f04a201040d989530b66157c2698a690af2082400f80410366094404d85791aea13542ab8560817348b464e409b92a616cc2af834f07961a348f08553017215042698a690af20a1c0dd809b041313ec30782af034a15545df409b876a155c26a842d10421d8c41185910e72155435e8f3b01363b5a0d9c041020707741b181c9250a08e40d9820a8083094400f820903ba0104081854307fe173c355806d0af1040e0ee842514d215e403688e70e164b64355870505221ab42af82650b96040c0c383be8207040c27d860f05c5040e306851d0b4501060ee91e1020629a414392210c6e15e438291e10082058c0b083c505d10e862fb860f21490a1e02385ba8207478421285cb0b7a15040c58193240601bc90c80230042124c066810304c908261048fad0e1503be07782b08413007c939820900da04f41028214841317442a085710ba2150490182850e160a1c8f082090ba601042c440f98af603e455d858884bb0974025857324420f0431c914f16450976023818b059506163858705050a18dc90140b98afe49b2025c3d91a6501062a7859f0ad9007e00f85b105f9007e0f085d10a76007c2d6813307c62c1a00fc04106c202e4681804b00820d840f085290b6202e468180470ba2060400f85430a56134c1ee842f013210ea05cc04106d20d849228a12808307842d885d10a820104910818d03860c7c1a3806d10f2174a020c1e10a5216c402383cb0ba215042a1852b04ba0a4c14282052406090c2e9806d11ce4b6438280b9063e192409381850166))))) (q (q (q (ReplayFast.packedGroup 6 0x5c2ff80af08261bdc01a870f1bc602540948dd3101e2fbc79f8347158e047403c82cd036202c41bf4095815e3e9c252802d002e17fc37b80350e1e073403c8353022e025487880b32095073625285ff08261bdc0d8904b03c2250c0cc4109a0be042480a41b1a006412c084c1f1040d01a601680170bfe02bc37b80350e1e01a4084807906a6448c0d881cd0e164b646ba8705243a0a140a6863704da0b8a0e6c20d1862254c82f81c1841a07c46ce8bc88363042403c912306f207f40cc905e812b02545638c3102ae2212084c3790bfe1bdc38781c10282049c084905f094214540d892d90e0a1ab40c941b1a0be05040d8811f1e2e0f341f289cc821317fc20986f70e1e07c40cc8207093e128480a810903c20d1c5be41c186f207f40cc905f0bfe1bdc38785151efa046404181b1958e04bc0b48f16833317fc209859d03e207ca034c0af21fa15bc0578035005a005c250904b00d243c4059c5ff0b3a07c46b889d480d3108403485ff0dee16744324017852602bc3878035005a1bdc0d88017210e02cc01e83790382066403c41c188021b9c09981c1093e138a0e0d035212635c443082c51c0102ce0e6840100e61b9c09980b30f563e2a059d0350dce36a42008413094a07040598fe8812713d48a64017815e0a4c8438379213e00b401e801700f201668229034802f02bc02c8293213e15b40d8802d006a40d425090872126104c37b859d0a1a35c43f9883b10c213fc2818e010bce0e6c09c81ed098a50bc13c8093011a3c94227852b0046005c43592d483fb03fc2528fba83e7388464f4059836201cc057802d0dee00d4034842100b215b484f84a110ca167481a405980d21bdc3878059284e1dbc1b8870b03e630c403c91b7182e066c16d82b517f107ce0ef8b7c833340d4849841300f6167406881291ba605044078bef005e11247928347023a01fc5598a7f09f21dc2068c59d1f160344252811703310736210807908020de4209807b206a16740e687710ebe092424f8f8b04ca2fbc2d282d1068649d20e6c03d00fe045c89f41c186f2325c71441b18bee00b204ac70b292a052c04a418f87821f9a057c02d0a2e1bdc01a870f010617f463240838e165254198404385c22df2020c0371b36017464e80470e1e4d24037915f210a070c5ff8927292a3f32016c035008202bc8818083031e406c03c8353005a100403c80431eb2203c3178fc1075e0f42021c043023a197c12a87790eea1f7c3f0878d057e0bdc5f786b71f82453405081390186273422783e509b9063e02080af0106387c70e820d006a1c3c02e8047193a054c0b081f300dd020e0578041006a020c80d81b10136063a0d8d10320ca059c0d892530c5e06ec1d7903a8363440c0998f5903624dc404341b1a0ca059c3bc87af22ed063e05780350082020c80d9103226612840b48f590c5e0ebc86d906482d3047c2c691890361020e0578041006a05a40f08e1f1c3a0834387813306fe16b4041889d0a824c547ac825d088a2a446e980fc82d3078405780352206387c70e913300ba327483c84c51eb2098c09781692085054e19e8376815f0274020c035008200dc8524065866607fc0fe81df06d608fc03d83670382054c03292d504f6063c36880ae808300d41408035039a0a1c203851700820a4c7f883a70e1e0a5415281b31e550a9601e870f023a01fc3b9881b04ba10b214ac3af07621f9c84d4293806e00d2143c041006e42ac89183a6839b07340b8908f007a0a1c26f8ff0850f36f409986e7080201cc059c0b309c5073601a81cd0503139c02041cd806a010401b90ab1fe2011c8379349075e426c2638db910363cac3fa835e808300dc84740358082073401a90a10487025c7654239979235d45ca41cd808200d40e686f7082608e42ff8243050206941038e808503025c11c42078b3a081ca3142438e1e025c667801f1cd908e60e68041006a1c3c039801f1fd23a4c20986f7206a097411c41fb834a38a481a41cd808200d417341978b3a07e417683a2808300d4020809d030f026474b4041813a010401a803b0132137c7474041806a1c3c2d3831d003e026404e8e64806b010401a8171032e01e4387820d00e6007c12181871d9607ec68b83d70fe6047408b877d1eaa3ef40e6804507ee445c031927e83f714d41d7841b00ee0a047aa41878e1e0834039801f006a065c0b880790082090c1438401030e1bdc0fd85350bee31d40d78e8102ce452c1978e571c8204a42578c910cce0b420fdc70f041a01cc00f8035032e05c403c804104860a1c20986f702e201e43878401030e14d42fb8c7504722df40fd81af0b92322414983d7021e04741758f17064a30c2149c5c902e2100438783af083601dc3ad82110966021416a8526850f0a1c1eb811d09c23d62143c535075e041c93b80771eb20a060dd827d84aa197c8b0817484871c3c1068073003e00d42008187032e05c480d90171cda1bdc2fb8243189a0f0480d85f7201e15541148fd6848701e41d7841b1e060474563812910ea3dba020c1970e1e0834039801f1d6243fc88186f7082e400c02082392095065e01a817108021c3c1068073003e061c0cb8243078609f41db83d7013204742708e4484fb02647384243807a137c28b860d2702026473a4197832e026475a41978e1e10040c3851713be) (ReplayFast.packedGroup 6 0x4b6a03ac09d00e903a61da8c3a81af04bc4cd40cf9c1620cc0cf40c582664efa03ac075010b4bfc74c40758c0a012421483c7019e467c1ef80c500ea2c2c5b6808522be359a042c0e9169901d61e380cf233e0f7c0628049010a359c8af807500c2157a042c0cf018a02140f383c701ae467c1f083eb078e4bfc56b845f08d601240be80e3093648841b780eb01db025c66740eb8396117c1e3804925961b343a987011401035e242855d1339033e062853d01d60f1c016808508be01240678b4d16c62dd44a189410a56161c0c080e316ba13ac278839b26aa415a067c0c5078e03da062c08508be0f1c02480c503ca2db45a680cf0b02159c56d80d716e903a62c0856715b615745ba40d792be51aa067c48f0916017c06740c581ae021406292a081af07944a040c58a461494236845f078e01241c280e309360eec0f28b5d169a298c5968b7501ae0a841cd80ed0772202c3cb4085809210a404282a3078e01241c883e105ca12541ed804f00520322042c8f1078e01241c883e125fe1194062853d01d603a424a804f051e127424a816d010a0f4c07c8b57165a02fc6aa825a81f301e40c5818301c619241fc809b0d7e312c63f85751619021607b8b4d0b0e072c0c0808501c60dbc328828d042903de0c5807681d329bc53b857514b6062c53140c591e20f1c024839107c2125424e80c50a92193429280e2818302ec5f340b380f202c608e80e8815f018402f894a8137025c764406b823601d2027c02f089100b6016804f00d60264070406b805a013c97f8186809f0274016d0a1005a428497f8242808707ac5b6402da1fe0a74121401781f21c3c00b825d0182013c37b8413005a1454387856d04ba010c387806b00f20d4c059905e80d707840844043801e0ffc3878042809f1c3c00b825d018244cc04d84a1009e1adc04d9133001e0ffc6908b631eb21724218404f8e1e0974035800e802f003c2328017001e030405785151c1e013c2fb901520be065c01b8ec8815f005c37b85f70059005e060800f07fe1c3c899809b01620b8400b80af045a15f2057c70f015e066a058c1df03ba01e40ec901a802f174429f83ff0e1e0b8405880170aa61582058c5d10a7e0ffc38782e1029a02c42a980f6829b0ffc38782e10ba202c4635853f0e4a154c63440c18182003c081c0492572040a088c4cd266a0d5207fc1e30ba100d600783ff0e1e01b4473870b006a020c1488285084a007c0e7929481f3119400740f78e261c64633402d8e1e00b2060c60d001e145c5b180c10b920d52060c00f0a2e18345b180c1045e432a060c70f001e18341ff80c111ce01b401a803701ed03063878517018101ae38780171aea01ac2b040178e1e005a07bd2ed0849005e00b856a816315346768c20815f26f411f40958a56089201ac6ab0e0a1ab4132402d98ca35d490e8017830a0442007c70f006a005c007802d21fe44e414990a10bfe02bc094880f17de3d541a3809507860d4c08e8aa906760ddc15c80f9156902be7de9139214200f404a83c3022e01fc3bc9183208e418204ad139214217fc70a8e130e1e1b9c8308083031e0f2c88b80950816405a04ac1e1075209ec1b08583026900b60078035005a04a49b8402d802e00d4016809d078602c401e80371f1e40e4034c1170582460403f81ed0ef21dc47e6918322ce04e407b402d813a003c09986e702e2100400b8f8f09c6127c0eb815b112a3ca2007c017006a003c01690ff225e00f403483c3024600dc850835300fe1de43f083f5057e05347aa863105920ebc837901680d344bc89c81410fe241848508d8b07ca0f340c98f55057e16348b5939c805b00d400b800f00d200b401b8094805b02740a0802d110a00dc84b8d8b07620f94a1c83cd1e51025604e90a880d30274058400f802e00d403490ff225e3ef407f912f001e0f0c89c806582924182007d12f06f200f4830913902320194850859d00fe1de43b8918322ce1d7c8bc83cb001e3ddc9ee4065a2723854709833300ca41840f68b3b202d01a600b803500d20252005c2c10015025604e83c3016202bc04a80df81be00dc85440df829200dc7c740afa2863f2428c86bd145d01a604e8035002e01a404ac037207101a604a840900d200d400b870f0b3a02bc0588379007a06c40ef836b0666037ca4a8b7d0b3a102437c8198836342a48b48f8e83330b6439181b101fa066453182a723a106c601e808102a6059c03f87790ee6460c40d81d3085a2d8c0f683b103be49d484b40df81be2d040ccc1df087e42a206fc03d06f22d0403f81df0ee2037c854415386923fb2058c037211502be04a840900d200d400b82932152422c2b68f8f06f2128c83c9368812b005c016803480d3005c01a85fd005b00dc8584017812a01a401680170bfe02bc37b80350e1e04a44078bef068e2b1c3d2807906a602cc03c811d1e2d025604a837900d200b400b85ff015e104c37b80350e1e00f4058807906a602cc387840100f2010c1a9820d03c63df4252811700fe1dc43af859302a61c2c96c8d75243a0a14171934d0b9d054e1068c3100ba32740a940b3841a07c411c94951862254c0e040b1806a1c3c04180af00d200b400b8401012a0de405881330bfe1bdc56380fd03ae3c5a058c5ff08261bdc38781f10332081c02184a503c23dba04ac069005a)) (q (ReplayFast.packedGroup 6 0x23c96a84fd031205f42248c528097012c03280db8802291c1b78133095a057469c406580961b6c9758b050796169c0329087150a440c87886970aaa17ec1ee89af01b60ebc10c904a81b73cfc03c906f200606f412a8bf080cb01e420086db0eb64bac582841d00ca0ebc659869701b614ac02e82250f62113c26e849d07ca221c12b919881b70ecc26940658db6100489680e50455012e032804b01b60dbc36e87570ea61a4407590ff1f4e3cfc0fe883c81d703ac849909f1f16315c79240eb81d6058409c814726fe1924323848b08ea156424a83af086e04347a4875d1f6104363188f590bf615546288c5d099231fa075c4d3012e03a60b08ec91cae390409c8cb481b704dc06d80dda1fe3e9c79f88c32299036e09b815b027210dc06d9117152a3d2206dc03d06f201e41d986311eaa3d648228f1680970194025836f024e1b7407587530d221a5496c804f86420c8c0f0826e8097019402590ff222e44bc66f8f548097019403c804b220643c487e8f3f06f600e4822904a809702ac0a0805d1b160584046837301b6141c1f2807d062a08ac227852b00964b543a4821b092e013c08640db875e1ec483793a8815702ac26990a5213e3a4c71c80d98766031e97792c528bd02ae269809708cd02a62158ec880cb02a406380ab21fe44e488b912f1f7a0464032807908e64cb480b40cb8766348c98d831501b20ca2063cd291bc6383c9fd8ad70232113c1d783148157057c05480450a36031c065807b24a621bc02e81bb22be0ebc13a80db02c2052c0a392db1a061a5424981cf015606a40d7937f0ea610e410a848c81b70d940ab8dc9011902ae022807b00ba09d492981610296051c96d8d0300521a4434a81cf019a506c0d480ab0482466432986c90095032e1ee84d300f2032c85280d181a240d2065c079012e3b2472b8ecf02923a02063c04515aa056c0b18d5d06ca491443f946922be0ebc063894b1a0605540d4919907b20f9c0659087220643c42fd8555157d032e18a822b089e14ac06594ad0b9d031e022829701b6343c0e790c9018e11840c6931502fd02a6092802d0d161a1c70f8e0f1b522c1436e80790bf6048c0c18e14805b20340548125008a04fc9df8d5d2621000e001802d010a09fa067c5972065010e1da83b7210900be1fb9311005e0372016c02d000604f402180cf018a05a4024842902d24bfc04c84d31d2a144c1e3860301d105a60c8927702d20a7444281411e4204e40c5416981320f7474a8e390942144c0b441918132057c1b793bf02c2049c09c8185053a3c840c5d14d1f0d06161ee84d31d2a0f2471c875d1c9d057e09793be819f000c021813d02be4bfc067415fa10e0a74067ce93277e04bc09384328087000c09e802d0086033c232815f07ba062c65e86030309062e1ee80cf02be42141bd805d1b3601cc3018185008e3274037908f0212070c2ca85551f0e249c18586a0830b062c7f241818d120eaa0afc0cf08ca421a067c15f074e033c02e92ff02e3101c84484a10d7e144c30181911a42461c790881f28d20ebc21640cf81323a5425086bf0a26180c69080cf1c720ebc1da946900c6134a0afd087009210a46d4807300920f1c865894f25fa0074030805f01c6252c8f9869502c649140e78143054604da03ac5ef234d010e03a800302be0a741d3803d0132010c727811700fe1dd48d1940880870edc14e82fd070a0e9c03986030a5e010c11581f5023a38e20afc00300ea0a741bc83a7005a3a4c20a815f1f16129408b94352069057e1c283a70252057c29783a724ee10a47928047023a07ac2a58a8c82bf424c4758f25023a43b203ac003005a01d43018075053a0e9c1db8099019f3a5435f8123019d01d614e8379074e427c74984a1024600f420a807f0ee24d4481a400380ea05c40019466821304a425781411b1620a47e683d926061d6a001c09d00ea05c40168109220a0614758815f030232f400191030356165465e90f106f6378c881805d193a011c6f0806f0aaa070c8af892718ba3f3456981ed09de4a6a0c0c18102bf04cc1b791bd02be3cfc09c8141229a3e9a0c0d003007601e40c08fa7032701a48254181a00601ec094880f028206046e9418b8a62010a0c2c08100ea05c41ee418183023cfa0b8c09d02e1060e55a8ab109e62b1a0b8c17117d9060600d807903d6047454189c1288e0b2c0274171853a05c43c740afa37a02bc928417182e2042403a80c50c0a14bc12880438a96010a0b8c109053a01d40b88097199e334475e852f076608ac0628079022e047472b81f51c8105c6297854b018a07ac3028b6c821301d40849467053a042474c40e3893a038c24d414d9dce412a071c44101c5042604e814d021200b414e80971d92134c4e2829d2322142a0a6c10900ea00b487e910521e2128420683dd029a400c01d81650ee2163403f8f3f0246046403c8fa706de050469541658a16165c825414da1e20dec8818d5b1af232bc3b880790d6e16341b78f3f0c5e04bc13181a30195042604e8108823707945b6410980ea00b4031825102120a7404b8e6d1d9214dc280946924a20ebc0dd8d410456059408c83ed1cad042687e83dd20061084442803b1b1604e47d38119229a01fc79f87790ee2494c3d7916703764f74298883481f314bc28040f79a060b2a075c75509b6) (q (ReplayFast.packedGroup 6 0x264001931d079204f472780e9036e031474a40ad81ca00a602283c708da0b9405682a31a5a00a406640e5812a04f40af8003263a3a640018095003e4c741ee83e901ca0ec4074c3a70132023408b8e4e81cb4d1c08040d986d20d8414d40b385ca47841c04095813a007e001931d003e025409e80b302a2100436d875b08ca03bc03c40cb834a0ac2059c0cb07fe01246d4806702224ae41aa83c7253e1bfc3648fe9084614ac1008f250ea6113c1b780b28197421c84f90a5263a3a4c9a3909301960dbc95180d91e49032e9a39087213e4c7403c80ab214a0fa47c581492069025600f8003012a043c0658151095201e44fc80e481970254001931d0f1e03ac1b7931d01b629ec08c809a812b007c001931d01961e3c232931d10e2113ca0083dd012a0bc2065c003263a1e3c065801f00064c7436e836f160a1d4c37f80e901da0442074c10d0006032c1b7931d268e134c04b83dd01b603a2086c15f0197007c00180cb00f24c74086804925720d541e3852b0402113c21180971cda02c4720410da68e4c7405583dc8197007c4ad8003016a007c98e808f07ba4d1c98e84e906f200f400a807f0ee21ffc15781030136128c065875e81ff4c749a38103007a01fc3b887ff06f2128c07f875e8207105c2078ebc81ff4d1c98e84e9019716642cd809701963af2079c117023a0fec79240eb8a360fa428340e5822e04747e183e91eb5036e0a29184811f29ec1f48508811b14bc115401f80064d1c00f808d2146429484f909308ca1f54843408d803e000c9a3931d055e3a6404b8ec91d7a11943ea8eb0803f000c98e84e9040a007c04690a3214a069406d82d906de17bc04740db80f2048c06d408d80064c7400f84e9011a0b641b78205055e069404785f527ed023e5d78b9514ca1484153884d274e47ac8ad408d800601e498e8123011a023c49c40dba14a428c03c80db1e4a00e403a40dba68e424c1bd931d1d260fa47c584a3049e1dec997807f1fd200f41519086811b4c7406d808d265e01fc04b803d1c8239b415183dc81b74c74157408f855e02363bc8511102a3a62041c09b213d013e08c90ec80673ca47908f231dfa144c182402da11e3cac858909b0a2612846d8401f8f1e04f2001c003020600b400f80330782000c20d813d013a44ec7ad878f110a050409c914d1f8500ce016813d003e00cc04e83c1220a44d47ad878f110a41bc0a08139203a17c47e14033a4ee007a016c0030b4e007c016831d0782023402784010db6036c20d82f10eb600cc2958083089e023c8458f211d1e21d47c3408f844a03f471c404f805a0f04047836f0dba1d5c3a986910d2a4b6493b804f0fce049c1ee80df813238e474a8e4f076e0b1a047c08f031e0f72047c3a7005a49dc0c78187013238e42148e95023a011c28984a109623992046c003003e027401640838db610041e08ad709ba12741f283f109561a445918523050501ee03d90bf022e3ea203dc12310d900b61e0802d214a421c850837900f60dbc36e87570ea61a4434a92d924ee013c79290350fce049c2ce8e93169e3e2a03dd0a52142104c1bc83c100f201ec20086db08361d6c792841d1f1612940508213206901ee03c803d06f2429402c909e805b00b40c793ec805b0f0401e802d08021b6c06d841b0eb601e420e807f0ef21ebc0199401012e10a41788e41008e14ac7568e6c80670f0493a906f165e465c07f402d878200b41b786dd0eae1d4c348869525b249dc02781270fce025c0b08e411d962b0472b402d80f249dc0c7809708523b240238509083e143a00fc02d1026007a016c01f000600b41b786dd01b61d4c96c8033013a42148458043211e42241bd85f90a261d845398c63183a302c2ce82a701e500ce001801f005a1b741b787570d2a1a443a992d901b648bc04e80430066013c093807b212e3c8c84a8fa31f1101ee001801525b20b642d3831d0132058409c937f030a19243238147124e156424581a100ca15542fc8c2914ee303c62982a706b60cac3418b4680cb0194855403382be00b62d3831d079600b404e90852116010c1d3908f0aaa17e41ee805d011a05040a581471f0e00cc790803900a701a48194033a10a423c2fc85551b36494c8af8d0318ba1384019402d805a027402185a7063a0bc44d7852b08021b6c3ad92eb007a09e404c87fb0fe61ff48d187630ffe1dec40e807b00a6021c79140538bf21554139810b2636162c63f8a770556014c9048402805b02741d38043079600b404190971e46425484d85f90a26115c2484083807a0e9c02183cb0132020c8548acb1e7642ac74a85f900ba02340a08f8d00d2116a046c08d03da06d462e8ad309ee13d42f492872635020e1d38065010618c47944083807a0de46dc90451e1d01967958db9216100b600a803d013a010c1bc80b5005a425c6d090952136163c2fc851309421d845398065276d00b61d380430132023c0418db321623a5c01680df2071023e04c803d1b5a3a540168f8d00d240da041c03d074e0de4289812309424edc2278a0b0106411473c887d24a5020e01e807b874e3a6c7c980692079019607385990b361154025c4511071007e001804b027a441401e8e231c4a44ec882911d22820ecc2fd8555033a4074023801f00f601740418c9d00de06ec8af81c310a23204493852b15a6) (ReplayFast.packedGroup 6 0x19c200815109520e9c06280991c9e39e401e8117058201fc89687790d6e02e48dc87e11816304c39a82f280cf000c0428027006a003c98e806d04b2134c1ee83b101323a546e58067103638e43fa83e91cf20d7c7278149074d02160138003001e4c7401a9087214a3a4c849870f04ba0b141d98083845240d2036c0270006003c98e803500da020c1ee84d3004e4c741d88151074e10044e48e39013204741eb8e648107009c001800f00da4c7401a83dd09a602647328e9b1d2a1464182406d804e000c007931d006a421c7f490931d26071c852404fa14a0c047c584a303f500d602792ff004e013c95c80270b4e020c18e80030e1e013c1e38355099a14fc4a792fd219601849108ea3039e0a2c142817b042a1724036803504ce141424d4083804e013c95c8097004e000c027808325fe3af4736810308163a02041cecf263a005c89c404f813a009c0278003001e054498e807907ba0abc06280971cae045c01e807f0ef2460c8238e80809f02740274067876250e2027c0270006003c98e83dd012e02ac98e8ec900060abc2ff83e91cae046410281a51d022a6c0a48fc6804f013c0428026809f009c2328083004e000c97f8067009e1ae4130404f804e4bfc02484290006013c041806709a60ed41518e39078e181c05986070e1e1bbc1da8c4a80cf020c013804f0136000c84f86b925fe3a4c6d483c700ce0a8c97e90cb1a5a3c94030805f1a06047c04a80d9020a16ac7c590a1149e20dc9874095823e1ae438786ef14f22b145bd80951a3202fc5fb409b8c02000a041c09d0006013c01392ff078e0a8c04180bd0a11013e0138465004e4bb4027809b004e4bfc134802725fe000c027809b0202026474a8041880a0ed4020404f804e11940018601004e026c001909f0d723fa4387804f015214c479285b522c6163204dc09d013502ce5378b4d0166312a05ec609012a16342278779072a144429592aa81670c6c18b80c11559026e013846525fe02cc04d40bb878e0124236812f070223c406482530a5606fc169404f8e1e01e435d804e8167009c97680030c121ae401392fd00c2432c001870f08ca013c1e381cf233a0aec4af83690e12066a054c12f0165013e0f5804e808314c405e402b876a3aba013c02b04fe00ac05d80a9004e026403380031d1e4c740708041211d02ee01580ba817b181c35c885508e102ee013809916a200f4056c2c30b2e39e2054c02b0152009c00186070e1e0264747931d042e3f942a5853118a902a60158b51004e000c04c8e650a6e181c2a5811a809f1bbc5bd402b813a009e01390a30006180401390a3210e00ac02780031e4a02a484f8133007a14bc0b180bb0d6e36dc227838f0ff614446c885ae8153180422b8095823e1ae42c681e90eee0f54969404f8006009c01590a300f21aec30090a31e4a01e449c87790a2246fc81a402b804e000c04a90872146180401580a9213d00ae09780450d7210a401590931fd204ac0278f8a812b000c0138045210e1c3c2149093012a06cc2704095a14601e401e909f0246438a015c5371a8e16d41d788571a5a468c84180c8804f025c01380bd1d99009e04b80030c1200ac04a81330152034c7588e41019a0de405693470d6e3b2c6db844f004e395c9608087044a1dc476785a920d1009e6db844f19a2333c09984af2496512401380ed1cd9034e14e931d26e20372066ceb11d7a00f43e88e80804f464401340ad9c8204cc07240a9998e138204ac0970056000c30480a9008a10a404a40a9800602b4054829d263a15bc87e8f3f1f4e1ae457540a99d623b247208e57258202a435c84a309ae1632056c003024e02b414e90fd1e7e03343ee40ad81f23ac204ac0030c120254056829d263a43f47d390f121fe1ae408c8165106102b67588ec91cae00f435c8119021902561f48545141604ac7588ec91d96113c04a8e6c8057000c03c86bb0c12025c38780ad268e03bc01580e901a60a744428f3f1f4e2b0487f40d38d763ac4720893901d61de2015c3c113424bac4c190af01a6361419b802a81df000c3879256815b000c03c86bb06a6182404b870f01de02b407b841d027a3ac479f8fa70072064a09ecb51007a04368c8893481ef12bc094944926e2031403c8ecb1c8204745628aa90cb60ce42458182815b01e4001870f015a04c4475931d1cae045c50d40ef800601e438786ef01ee141c077851a81ef1aec63180f7263a3ac48768ebc81ef0d04876856e81df0fa42a28ecb1d62448c76440ed808e03da075c5111f7103a61e080030e1e04a42a3926500ed039605d8162819b1ae405d40c5828a373a05dc0c50622476c5318a9101762cb2062ca7916f62b1405d830917ed02b60228b4a812b14dc268401fa10a42547c48f230e060b1c1b783a68007007c409801f015a169c18e8003018a000c98e83dd003e4d1c26983b1015a32dc001931d003e026404a8e9507ba4d1c26983b1019a18c471c40cd803e0264001931d1d2a3a6c1f4815f1c9e0e9c0a48e78818b0f1c1ff8049072614e41008ad725961bfc364874f0ea61a541b2816a815b000c98e8e9900064c7404a82fd027a019c0568049078e432c97e894f1a5a069c02f91f31296053c92286951ada257a056c003263a007c0568095268e134c04c8e3907ba0f24062814502b6043c04640c5803e)))) (q (q (ReplayFast.packedGroup 6 0x457c0168dad012900b602e804700de070c64e8015007a0e9c1bc931d0246012c01680591b66025202cc3790942144c3b0837d276e04842cc859b08aa1144791876d0aaa1e440738a7080970e9c98e809b1b6636f48228d6a806b006400a8003002e009c021800b263a020401a804b1dfa3fac0a98db91fcd012e10784d9159500d601e8379263a02042f680b524a606ec8af80351a7e3fac0a98fe71fe2155409184a10a261d845388851276e16642cd80e70a66012a01ac03d041e3cec3b5402f8ee61d62013c00b005e00d40558026806b00bc00b909300061894a1e93bf02be0ecc05581271e4a019c84f402f802e002c98e90a1005e108444292771b1604e48be8f24805f005c84983a7214a002c98e90a1005e427c08480d0805f00f400b90a500164c74850837900b1006600c801700162d44055908900162d4400b802f210a0dec843931d0102038484680030bda010c067876080330064017c01700162d44843908d197a49d47f281ed049640ca00cc00b16a2005c842837b00162d4400b908d074e421c98e808101c2101c02e817102123e1c73d903280170f740018625002e0064005836f005e01b40478473006901b60178099002e00f4056827e805f005c001862500160dbc00c8047005e01b40478473213e3c9416384c280db011c01780030bda428c29782790ff6144481a8597231d019e1638f8a801700640018625002e0e9c0338099076e01b413f8259081239e42ce808d1d2a100436d875b225a393c24f81170015023601e8379208a05243188e971c9e0fa471c406d85fa0e9c00180010a5e0234243811d022e3a5471c81f51c9d019e00b83a70032011c0018625005e019c13f90a5019601b420086db095e44b2036c0171b52000c000909f097643da033c047005e36a41d38003000214bc0468487023a045c84f8f2503ea3e2a017c3b30852424a00cc017003200bc03380ab074d019e001862500020bf404c83b71cca39e429a81670c260cbc0dd80af1c7100be00c8017005e018c04c83b71cca3a5473c86130c6201b2017c019002e00bc001862506de4a8c01ad3bf024e037a017c043074e0264732820f1d29006601e80030c4a005c7498fe90a6a40d401a80192822113c1c787fb23060e8c85240198006189400b8035074e006420086db214a1d6c06540198006189400b8035097a3fa481a81670a6a0e9c19783fd1e4a078c2a58019005e2a3201ac017000617b47498fe9206a00d484980630a6a427c4568f25214a06948ba8276806b104412690a4805f03cc0174017813a00d4033805d008e01bc0e180030c4a327400b80011bc60252033c419002f005c01a8067053a100402e80470006189403786db038604d41f290792259023e20086db000207840a8943d148e505496c84ad095612fc3a88685287d019e04e8035002e025c001803d040a3a0476781a50c4a188436d84010eb6395c8c080790266078423992c1150100d60338035002e023c98e8421110a02ac6c5813903c6027403c87db1f4e120408b8131059d023e20c8067813a00d40c780670a1e059c15786c528c500d600b80ab006a106404e931d21e2412c80190ff081a102c8814035802e078c00186250bda00d414e86db013a01e4200875b09c2023c20e83af225a08ac29584be806b027401a408f807a1d6c975841d00fe1dd48d1808f0ee21ffc98e80770376457c059900f0c823dbc7818555263630e40499016816700f43ad841d00fe1dd43c687790f5e0f5c01e90e904aa05cc1c38174805f011409891bd02b60d941b9802e8157000c09993bf0c49026e92981c300ba32746d24017813a005a038c07100ee01840e740178006005c3878624809f45ac2c640178006000400b91051bc643f420c805d004e026c88190f106f64c7487f84a1079605348014017809e009c00b409b808e327403781c30129009e98e8003078232f493a9419165e49dc03b8c8d2756120c24486250d2a18e41d24017809e017400b8027008e01bc0e1809a815318d4321847527f5026e83783af00ba327400186250002026c05486311c1e0252054c05d193a000c31280011a0e025204dd06f075e017464e8003000211cc2a2851b062a113c9fd8095924e1fb47e640278006189402785ed0136025405480270c8218c478140278a6a009c4568f488153026c01e862f24a615140af83af0376146c03f83150ef21dc422787630ffe0f5c80785552636164423b87ea813744cc80d81070c620f5c7ac812302be01e204ad115004e4052047d01b1b2e446a027c017009e094404b8e6d0a6a49dc280404f809e005404b8ecf1d923af41d98631011e046407f4067812e3a02027c3cb000617b41bc80971d9e3b247658ebd034a12842aa929b0b3a3a0201ac50f012e3b3c75e80278766067200bc6210007000c97680168007005c0138003268e003a00bc04f002e1194033401789a6005c0018067006a09641da80991d2a372c042c81901071ffc1cb82ac80db06ec9288e38802f009c001870f00ce097401a9093214a0b140278e93002e49b41d78082802f005c027d2ff00cd005e0338465006a3fa401390a52126103c1bd80670006427c00b803b00920f1c1aa8029040234b42958e39089e013c05883a6802f005c8504067806a009c001870f001e4c74036808507ba134c12c83b10bfa) (ReplayFast.packedGroup 6 0x4b402680770096084475d800f0a2e08c459340178006026416e8e8f003e10042048031005626ac0968e9f1c7a005c22793771ca6017473e406d855a4d7c238406b8c2e4daa02ac3b700a9019e00184270016071400f85a7063a185c92f936d00ce2af41998136809b000c213800b003e169c18e804c80ab022c705404d8c2e1a5c1ba925f048a34e2020c44f27d646ec089401f803e109c5a88033076e029200fc09d0006007c04c82d6803f007c001842701ea002a00fc09d0132010400f83c120de000c3228e8e803f010402380730132000c2138031001600dc0e48cc500de008c0288c491d72000c213800b0132180c1da8037009a0ab471e8801237a0e2c9118eb3003e3a7a026c6030006109c00581c9006e16542aa82ad08fe20040f68773132624e474f4041884e001c020800301320b740018099078200ec03b81bb26ce39f2020c00301320b742138031001600dc02087790a220132020c003084e002c01b803b00fe043c9b68ebb00823acc4d584e100a900c600180311d5d015674f89391c79014e0948abd0de501361838e7c8057000c015404b9cd2502c74f4043a17e3a940e390e0807f0dac695812f029e4f2c011825e8067109c00040178cbe1dd43c687710ffe1de43d7811d04aa00ec0588173018615a486a400388ca000a009c0db010d000e2138003000f00dc00040038006005c00392ed0006074421380991d7e3a9400080131daa0ffc974804b068a3a0c2ce805d0066197c94f8e4280670ed42aa837b0ef21dc427688690ffe3b4c2f1839d134e2232009c4270002004c2ca8ea5006604741cf804d1c85001e0018007002f026476b4007884e00040b780030132335c00e80030132109c0008ed5000e004e94b8e6e800f1654213800106d648f40194003a5da012421380030b4e0c7400b804300024ba404c8ec51d560bec1da812300764cbc3b9881b0026382c003401385f63a240b3877122ce1de43d78405076a3aac01f93631c920144004927f07ee004a021c0170006169c18e842700020264673801d878e3fdc0024017a5da000c2138001003a026402185a7063a02142fc83b51c16005c1e38ff700b6391200bc003003a109c000809925da010c00b858c80874ba47508e6b02464cbc3bc87af078e3fdc1aa8e3f0a5605e473f401d884e000400185a7063a0ffc04c801d253e32a4002401da5da000c04c801d084e000405a805306d6169c18e83ff0bf20ed46e58e0b0442010c3db8ede8087077c1b5861705f2317c36e92730b4a010a029d2ed00060264042801d87fe007494f8e3e803b109c0008ccb0b4e0c7405a800583be0dac1e38355022201dc0ea80550579000e001800501323b82002c003084e4bb40028000800f1edc76e400581323b1494b837b080a0ed417d82b31d11000e97684270002000c04c8ec3000a1d940918017265e001a00bc0830ee100162138001000602640028007a52e0c32002c00325da02647618427000205bc1bd83b50aaa014c20483c725fa01dc696805b00a2457c06b8edb14da0e247238e87003a02dc725400381324bb42138001000a001c94b837b0be616540b783c700b6000c00b812303de00ec1a4400386f6000c1e140079d421afc00b8123000e00e48e981ef1c7e214c76083e91a9e3952002c42700024a5c976842700020264035837b0be616540b7820d078e016c002800302a5001697e80510b2a0014101406b80d64a5c735406b8b2a080c0198857023e1eb405d8e3e80d30ebc02d40139d563a240098e5e80cf323c1054065825205149d18d5f247101763c4916b0b41016634581808087077c1b6823b008622d418f40538bf23b82025c5f91dad010e02a91c9006b486c11b40118232128c2ce82c100222d62019c03b248e080a017cc5f026d00b60ed9278803f188c73e40178be6469a001c3b50ec1000600186210c4a005c005801f2572000200fc0030c42002c95c801f0006189400b86210dba002c1ff836f009200bc03183bd06ae244c03585c30a7200b2017c0030c4211bc00540018dba0dbc0248001078e2b5c08886ff0ea21a54038402d85960c7c8a792d9246e4ab2013d35125c5007e00b800302be189200ec51303ed005e00592ed002d006601c80b0802f000c005862500020f1c56b846500924bf44a7801d0052018402f894b23e6058c09b81450286028c071400b802e0064843800b263a422c00f80ab2112144c016908f00061894a1e804302be09cc3ee8f2102c2206c7c3813901224ad200fc019002e00b4842837b210e0e9c005931d211e422c00180010bda010c00f8f210072009c844810900a63e1a013c3a71e4200e48229032803f4c748458d9b0a8a026c270807b1fca4224017932e803300b400580190156009c98e805d002e000c0008625008650f49df815f0fba043c00f81610272052c0a380a9006a00cc0324035808e340c0374033806600d485484531f1d00d601e8db91f1a3fac050930b24820ada019c0331595006600c802d831e002a00cc0030c4a005c013804300160e9c00c805d000200f401684010db61d6c01a8047193a01bc0e180951a3a01a46b54035802e0e9c001862500321b6c200875b25d600d401e800b09b23dac0348fd0806b3bf41e88ee8805b000c3128017004e010c1d380190016017400085ed006a011c64e806f0386)) (q (ReplayFast.packedGroup 6 0x41603c81c901d301c404d80571a4620043dc80e881f300344d58079041a01cc03b923100b634b456b81bb00a6048403288750135014e106807300a5025e01c809700e6043407c800d135601e408e8105075e01dc91881bb0086048629a827c820b003406d810507ae010c0ee864503924a140418c49246a058411b852b027207b44b6838c820b003408240f9801a02ac31888ad075e14d49188042813314c407c807e811b02348c08098823700040b787b682334db4000407d90ea033c032807d0119045e94b80008227432c55e8160821b0034000410b8102104414c4109824a0c940b140ff8b2e03fa082c0e301ea0002081c6b1035a099203ecc4700f9040607d80ba805b04bc01640ff8c0207a207cd163043903de020806d038e02f2079c117108903be99e8e2e81db07e4714404f809e0e8a075c0d301ea023a074c05503f2167452540e7882e17bc12640e580ce029c3f1808e8007000c28340e3800644f2070c0031c1d01e6001807881bf000c70e40dd8006389206dc0031c3d03660018cd081af000c28f40d580064062069c00320c503460019130819f000c89740cd80064402065c00321e1032600190fc818b000c87f40c380064412060c0031d6102fe0018f3e817b000c6f140bb80063c5a05cc0031ea902de0018f588167000c7a940b18006341a057c003220502b600191388157000c89940a9800635f2053c0031f4d028e0018ef08143000c7be409f8006395a04ec0031f81026e0018f6e8133000c7de409580063ec2049c00320bd02460019056811f000c825408d80064182045c00320cd021e0018e80810b000c83240838006446a03ec003222d01ee0018f4880e3000c807406f80064452036c0031bfd019e001900280cb000c80b405d8006407202ac0031fad013600190148097000c78140438006406a020c0031a9900de001809e806b000c720403380063b3a018c0031d95008e0018e6c8043000c764401f8006333a00bc0031d79004e0018ecc80173b44001c003006e00ca001c0130132109c00b8ed70006002c00f80210c8a39d2010c00301323ae49a392771dba39242508513023e12c200fc003084e002c0098099003e005c76b8eb9076e3b142028021008e07240ee806f00d648d4772852b046611c2010c4270026026476284050006002c00b8ed71d720edc01e8e75056e468c40e84711dca4db408783d6802f000c009842700160084322800301323ae41db803d1cea14d400b8ee509be4d1c76e40218006109c005801f080202640098eb9076e00f467385a7063a00c402381c903ba0e0c03785511c92008c0108025246a31241ae81950a8249cc129879d0b8216dc132842502a21fdc26e8eab0082397a018c003084e002c04c80131d720edc73a89ab09c23aac26c8e48802f000c213800b003e100404c8eb906ea1b6c8de89ab0eb611f41154013884e001c04e8017002600c41db80470132007c0018427001607240ee864500de01ac02892350a5609e43f991a30ffe207415682731d7e14647634031803e004c00180991d1e07740e480171d66011c2049231059601bc03583af006201440368eba8027005c0098035076e018c1e093470bf20264a3480770376012c3098e8500aa3a0a01ac013002e02640018e8f05ba00ec9a3800301323ad47598063078201642fc8409003e109ca3480771c7a06ec73e80670b3a3aec2c6800f0dee1de43b882310f5e21a412393610bc6159c4974013802e000c2138035007a002c00980450086013415b87fd0ef64a9c03f810f25324c440ad816307ee029a026c017006a004c0218003084e002c1db83790bf202641a28e710ec2167473140438006109c00583b7007a02641f492a700860adc3fe877b009a08f41eb404d9cb21e2475240438006109c0058099068a393473381491cc5004e001842700160edc2fc80990026013402180550c623912021c03d056e1ff43bd8003084e002c04c801f1d7e390c02e865f03be010a02ec2b70ff61d8c29a8003084e002c04c801f1d7e3b4c08584df037601ac76c404d81320d1473582ff1b7239c2009c3b7007a0de4204809900960adc3f987fd23461dec40e82730026390c71b859d05521d7a009c3b7007a0adc3fe877b0c62197c00184270016026475f804306d6004a025c003084e002c04c83450c620bfa01ac0170bf202640018eb31d1e00c41bd83b5006a38f402580450132000c6628409003e169c18e803f07d23a7c72980111cf900d61da837b000602642fc803500973ad43b0859d1cf900d61da855506f617e42048099000639f42ce858d0ef21dc443487ff0ebe178c1ce84a30dea11dc8fc8e52802f005c023801f084e000c00589ab039207740378383004a4c341b880348057009462480352619005e00b802b00c60f0402c9347076e00f42fc8099003e000c213800b135604b40268d2d086a11f403f83d70ee639c473b881b02ed00ae00b83b706f2007c20085f90132109c001800b135604b40158425009614d41eb847d00fa12bc3ad8265053e16e42df8b6c809702640018427001617e406a8e711cce39ac17f859d0aaa13b449c402b8006109c00b800b1356007c09683b7007a100404c806508fa01fc1eb877101aa399c7358e4d0ffe285c3d040178132000c7478017268e0f0400180991d6a331400f84271356) (q (ReplayFast.packedGroup 6 0x30400b8051014a077401985e524690016001800500160044009800f0012000c00580110026003c03c84650006003c06080150ffa1dec3c48939013e23ac01a40158006345c6cb83af002e49dc03b80590069003e001801f0042003c03c81d91a3600c43ba87b700b6468c06083af1a2d003e00180210066036400f836b003a03040078035008a34ac01f9277027200c41e58017004e20446cb400f801e0582008c0030016004401080f5018200a401a80ff010d004600180f508ca0302002c0030022004c00180f5000a0302008c003002a00d430b8010800b11940018015006a0014009802106ea036400f80f50b1a03043b8916724be04e408992b5013d005600180d9066a00841ba92a724be058c03c8139024a027c68d87790ee2460c8b380f3010d004600183750e1e00cc0b6820d016a001425e8401064e1b6c04380790ea61d5c3ad90d30776027c17487e301ae00dc3c38846800b000c05a837501b2007c92f936d001e03040028113026d003e00181390042003c29a80311c0a051404f400f8006008422b811f0072128407a8013001e1454005925f06ea185c9b681390412008c29a80191c0a01e4093809e801f000c22b93b709620ebc9188022801326ac0864003801a0024042800d0006002405b9277001a000c00480b7001e00a4057400f801a002400180b7021a003c02180db066a042408380ab08d20272007c03d001a000c00480b701b604340e4802d021201e407d809c80130094008800f001a49dc00480550056023a004c0150076006c00680250746460c3bc807f021e1e043de87a302ce16740fc801124ee003c08680f7082e04241928159027245949f7800900de4f7404a4015802249dc0868025001e0034033801500e100ae0e38090804b00a4008c01b00060034059800f009604341068073004a02fc3db92ed017201ec250837b002100960068003003602cc007804b06f200ac03d934701721284008c0bb082e03b2007c00d021a000c02381c9022e0b2c0178003021a003400d800f0022011c0e482cb022e00b403c8123004a029c04a8015014100960848125141618fc342868726da4aec10f80dc802302cc4b380e10211003e086800d082e006c00781f9004a072408b802d00f24604008803d01910096007810d0392011c0068003022e0b2c05f801500f5003e078810d0392006c006820d00e6000c05d80a90126045c016928501d6023c03c802500be018462481dd00d600f4652829b046e022c9de81ed001e023200dc01b021a12e4270401b88ca00340868003017e02c401e8041078210a44d58077003601e4029810101450106232800d000600be05f807b0057003408680030176005602b859d03f200f420b80811ac60ecc2aa8d23002a11fc4008807101217dc3fa8d7110d21e0c1c6942f0bd64fbc331852d087a19fc1e7402789422bfa007c32d0a2a03ba001c00d001e000c05a8001041a01cc01380db015e0ffc08b8355078e01240028391008614ac03c844f0031009e000820d00e6003c05a8081005e01e408e802b25da0ffc08b811b08ca0f1c97e8271084a253c0138111189206e4135813702060b7a015c02f001e000c05a802b0082032c1e093471a5a0314001806700f2003c04780e5009e10d40644041805e01e400180b5001e00ac033825500020e642aa804128be0ebc03b821122be2cac111808f03f22e22020c00310021ee41d1808e805702f4000820d00e602040ee8047039200ac942402f8002003c001836b03be00bc02080670c8a48c493980cb075e17b42aa8229011d010600180011356003c01780c9009e023a017c0011356083403980b5022e0014013c0e10082013c054400f801e009c0068001000600e4017804d0192047c03a809900f2019c3229231075a032c1d781ed1a2501364d58079051224e406187790ee2046492f918322ce04a409c80eb08f2029a017c11708ca4bb4017804d00de039c049402f823e4bb4232811b022e165401c807d0bde01d404c81e900f2026c260805c804f00340078003019a045c23280d501a2013c069400f801a038c00680030072000406f80af0f6e4bb423280ad0106042c05584a106f6047c0138084800704341068073012e020400680e90006003c03b83af0782029401780c703ba4a1491a852b04f21fcc3ff945f00de01b404a8c49058d00be1d7800301fa0f5a007c00d012e03a407a8003001e03f410680730f96259c1eb8875075e016c067400f839200341068073070a026c06a804d005e0dd41b5823500ba01e400780690e0500be006804d0136083403980b5058e0ebc02d8065022a04ec28a8e0502c60174295802e8007089c00680f5010201e400180a50c3a0ebc322807701aa01660dd8120800703a40068079041a01cc00183c100c64d1c322807700b206ec55e925f02420134032912300b9000e0068079000600341d78077246206ec0908640800703a400680b50006105c01c83d7018e077402381c9250a009404440c7809a031c03840e9801a02044d58079023a03e41d780a5080203a49bb844f062903a607c83af001a26ac03c811d07ae0f04082918d001a26ac07c83c101020ebc0528079023a0f5c0828417007202d407481dd008e4a14044c78b032a0144295854123ea0e340b082370fe604e40f6808881d301e408e83d701d1) (ReplayFast.packedGroup 0 0x3400380010006001401181c900ee045c3229285075e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35827 : (runProg 6 (evenMask 217) (s35827,get4 s35827 0) p35827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h22 h38 h52 h68 h70 h80 h85 h108 h112 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s35827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7522,(R u1 Z3 1)⟩,⟨(R Z1195 u85 85),Z4626,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1939 101),Z5658,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2870 52),Z6577,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z300,Z3863,(R Z7641 u119 119),Z300⟩,⟨(R u27 Z1377 27),(R Z5088 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2197 108),Z5865,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7099 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z4242,Z7745,Z647⟩,⟨Z1531,Z5403,Z1531,Z1531⟩,⟨Z2404,Z6197,Z2404,Z2404⟩,⟨Z3241,Z7206,Z3241,Z3241⟩⟩,⟨⟨Z913,Z4440,Z913,Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5508 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2663 52),(R Z6429 u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3388,(R (R Z7330 u85 85) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3694,Z7554,(R u65 Z24 65)⟩,⟨(R Z1223 u22 22),(R Z4672 u112 112),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z1997 101),(R Z5736 u112 112),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2908 u116 116) u119 119),Z6625,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4052 u76 76),Z7662,(R u1 Z411 1)⟩,⟨(R u27 Z1397 27),Z5123,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),(R Z5946 u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),Z7119,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z690,(R Z4314 u22 22),Z7784,Z690⟩,⟨Z1549,(R Z5432 u22 22),Z1549,Z1549⟩,⟨(R (R Z2460 u16 16) u44 44),Z6256,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3273,Z7228,Z3273,Z3273⟩⟩,⟨⟨Z936,Z4490,Z936,Z936⟩,⟨Z1788,Z5548,Z1788,Z1788⟩,⟨(R u37 Z2720 37),Z6459,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3445,(R Z7351 u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R Z7579 u85 85),(R u1 Z44 1)⟩,⟨Z1254,Z4712,Z1254,Z1254⟩,⟨(R u121 Z2093 121),Z5776,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),Z7045,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z478,(R Z4112 u76 76),Z7692,Z478⟩,⟨Z1455,Z5186,Z1455,Z1455⟩,⟨Z2332,Z6128,Z2332,Z2332⟩,⟨Z3179,Z7140,Z3179,Z3179⟩⟩,⟨⟨(R u80 Z752 80),(R Z4354 u22 22),(R Z7817 u119 119),(R u80 Z752 80)⟩,⟨(R u91 Z1586 91),(R Z5460 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z6357,Z2585,Z2585⟩,⟨Z3295,Z7251,Z3295,Z3295⟩⟩,⟨⟨Z1016,Z4530,Z1016,Z1016⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5578,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2790,Z6492,Z2790,Z2790⟩,⟨Z3525,(R Z7375 u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3820,(R Z7607 u85 85),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1347,(R (R Z4960 u22 22) u76 76),Z1347,Z1347⟩,⟨(R u108 Z2147 108),(R Z5847 u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2953 57),Z7067,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4166,(R Z7721 u119 119),(R u91 Z557 91)⟩,⟨Z1506,Z5329,Z1506,Z1506⟩,⟨(R Z2378 u112 112),Z6160,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3201,(R Z7170 u119 119),Z3201,Z3201⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z4396 u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u80 Z1635 80),(R (R Z5489 u22 22) u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2646 u119 119),(R Z6394 u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3325,Z7282,Z3325,Z3325⟩⟩,⟨⟨Z1139,Z4576,Z1139,Z1139⟩,⟨(R u101 Z1893 101),Z5603,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2824,Z6538,Z2824,Z2824⟩,⟨Z3603,(R Z7500 u85 85),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7528,(R u1 Z9 1)⟩,⟨(R Z1199 u119 119),Z4648,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1961 37),Z5685,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2874,Z6598,Z2874,Z2874⟩⟩,⟨⟨(R Z326 u5 5),Z3873,Z7646,(R Z326 u5 5)⟩,⟨(R u91 Z1381 91),(R Z5094 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2205 108),Z5871,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7105 u85 85) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,(R Z4256 u22 22),Z7756,Z668⟩,⟨Z1537,Z5409,Z1537,Z1537⟩,⟨(R Z2429 u112 112),Z6221,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3260,Z7212,Z3260,Z3260⟩⟩,⟨⟨Z921,Z4448,Z921,Z921⟩,⟨(R Z1733 u38 38),Z5516,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2667 52),(R (R Z6442 u85 85) u119 119),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3397,Z7334,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,Z7560,(R u65 Z28 65)⟩,⟨Z1232,Z4680,Z1232,Z1232⟩,⟨(R u8 Z2029 8),Z5743,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z2915 57),(R Z6665 u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4072 u76 76),Z7673,(R u65 Z437 65)⟩,⟨(R u27 Z1401 27),Z5144,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6104,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),Z7125,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4324 u22 22),(R Z7789 u119 119),(R u80 Z701 80)⟩,⟨Z1553,(R Z5437 u22 22),Z1553,Z1553⟩,⟨Z2537,Z6264,Z2537,Z2537⟩,⟨Z3277,Z7233,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z967 91),Z4500,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨Z2758,Z6464,Z2758,Z2758⟩,⟨Z3460,Z7356,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R Z7588 u85 85),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4720,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2106 121),Z5783,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R Z7051 u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4130 u22 22),Z7697,(R Z507 u76 76)⟩,⟨Z1476,Z5190,Z1476,Z1476⟩,⟨Z2341,Z6134,Z2341,Z2341⟩,⟨Z3186,Z7146,Z3186,Z3186⟩⟩,⟨⟨(R u80 Z757 80),(R Z4360 u22 22),(R Z7846 u119 119),(R u80 Z757 80)⟩,⟨(R u91 Z1596 91),(R Z5467 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2589 u116 116),Z6369,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3303,Z7257,Z3303,Z3303⟩⟩,⟨⟨(R u68 Z1027 68),Z4538,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5583,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2797,Z6502,Z2797,Z2797⟩,⟨Z3564,(R Z7390 u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R Z7618 u85 85),(R u65 Z127 65)⟩,⟨Z1354,(R Z4989 u76 76),Z1354,Z1354⟩,⟨(R u108 Z2156 108),(R Z5851 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2973 121),Z7085,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4180,Z7726,(R (R Z588 u16 16) u44 44)⟩,⟨Z1513,Z5335,Z1513,Z1513⟩,⟨Z2382,Z6165,Z2382,Z2382⟩,⟨Z3205,Z7176,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z859 65),Z4404,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1644 80),(R (R Z5493 u22 22) u112 112),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2651 52),(R Z6402 u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3337,(R Z7307 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4588,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1897 101),Z5630,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2831,Z6550,Z2831,Z2831⟩,⟨Z3616,Z7504,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7533,(R u1 Z16 1)⟩,⟨(R u8 Z1207 8),(R Z4656 u112 112),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1971 37),Z5700,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u52 Z2878 52),Z6609,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3879,Z7651,(R Z349 u72 72)⟩,⟨(R u91 Z1387 91),(R Z5098 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),Z5890,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3090 108),Z7109,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u6 Z676 6),(R Z4288 u112 112),(R Z7766 u119 119),(R u6 Z676 6)⟩,⟨Z1541,(R Z5420 u22 22),Z1541,Z1541⟩,⟨(R Z2433 u112 112),Z6237,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3265,(R Z7216 u85 85),Z3265,Z3265⟩⟩,⟨⟨Z927,Z4460,Z927,Z927⟩,⟨Z1760,Z5536,Z1760,Z1760⟩,⟨(R u52 Z2672 52),Z6449,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3432,Z7340,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R Z7567 u85 85),(R u65 Z32 65)⟩,⟨Z1240,Z4688,Z1240,Z1240⟩,⟨(R Z2060 u72 72),Z5749,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u57 Z2928 57),(R Z6712 u119 119),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4088 u76 76),(R Z7680 u119 119),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),Z5168,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6114,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),Z7129,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4336 u22 22),Z7805,(R u80 Z710 80)⟩,⟨(R u27 Z1560 27),(R Z5442 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2554 52),(R Z6286 u119 119),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3281,Z7240,Z3281,Z3281⟩⟩,⟨⟨(R u91 Z977 91),Z4508,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1819,(R Z5569 u112 112),Z1819,Z1819⟩,⟨(R (R Z2777 u22 22) u38 38),Z6474,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3496,Z7362,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z7594 u85 85),Z88⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4728,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2122,Z5807,Z2122,Z2122⟩,⟨(R u121 Z2944 121),Z7057,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z511 u76 76),Z4140,Z7704,(R Z511 u76 76)⟩,⟨(R Z1495 u85 85),(R Z5218 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2350 u38 38),Z6140,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z7151,Z3193,Z3193⟩⟩,⟨⟨Z765,(R Z4368 u22 22),Z765,Z765⟩,⟨Z1619,(R Z5471 u22 22),Z1619,Z1619⟩,⟨(R Z2593 u116 116),Z6378,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨(R Z3313 u112 112),(R Z7263 u119 119),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R (R Z1063 u5 5) u22 22),Z4546,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u37 Z1882 37),(R Z5591 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2801,Z6522,Z2801,Z2801⟩,⟨Z3570,(R Z7489 u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z3833,(R (R Z7630 u85 85) u119 119),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨Z1358,(R (R Z5037 u76 76) u112 112),Z1358,Z1358⟩,⟨Z2161,Z5857,Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z7090,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,(R Z4194 u22 22),Z7733,Z618⟩,⟨(R Z1522 u22 22),Z5340,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2387,Z6178,Z2387,Z2387⟩,⟨Z3209,Z7180,Z3209,Z3209⟩⟩,⟨⟨Z898,Z4414,Z898,Z898⟩,⟨(R u80 Z1649 80),(R Z5497 u22 22),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2655 52),(R Z6410 u85 85),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3372,Z7314,Z3372,Z3372⟩⟩,⟨⟨Z1152,Z4598,Z1152,Z1152⟩,⟨(R u101 Z1902 101),Z5643,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2861,(R Z6561 u119 119),Z2861,Z2861⟩,⟨Z3620,(R Z7510 u119 119),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7543,(R u65 Z20 65)⟩,⟨(R u8 Z1218 8),(R Z4664 u112 112),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1985 101),Z5715,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2901,Z6620,Z2901,Z2901⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z3883,Z7657,(R u8 (R u6 Z357 6) 8)⟩,⟨(R u91 Z1391 91),Z5104,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2273 u76 76) 108),Z5910,(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨Z3105,Z7115,Z3105,Z3105⟩⟩,⟨⟨(R u6 Z680 6),Z4300,Z7773,(R u6 Z680 6)⟩,⟨Z1545,(R Z5427 u22 22),Z1545,Z1545⟩,⟨Z2449,Z6245,Z2449,Z2449⟩,⟨Z3269,(R Z7221 u85 85),Z3269,Z3269⟩⟩,⟨⟨Z932,Z4472,Z932,Z932⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u37 Z2712 37),Z6454,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3437,Z7345,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3750,(R Z7573 u85 85),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1250 u72 72),Z4700,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2064,(R Z5769 u112 112),Z2064,Z2064⟩,⟨(R u121 Z2932 121),Z7041,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z465,(R Z4098 u76 76),(R Z7687 u119 119),Z465⟩,⟨(R u91 Z1427 91),(R Z5176 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),Z6122,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z7135 u119 119),Z3172,Z3172⟩⟩,⟨⟨Z724,(R Z4346 u22 22),(R Z7810 u119 119),Z724⟩,⟨(R u27 Z1572 27),(R Z5453 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,(R Z6350 u85 85),Z2573,Z2573⟩,⟨Z3290,(R Z7246 u119 119),Z3290,Z3290⟩⟩,⟨⟨Z985,Z4520,Z985,Z985⟩,⟨(R (R Z1840 u4 4) u44 44),Z5574,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2781,(R Z6485 u119 119),Z2781,Z2781⟩,⟨Z3519,(R Z7368 u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R Z7599 u85 85),(R u1 Z103 1)⟩,⟨Z1330,(R Z4938 u76 76),Z1330,Z1330⟩,⟨Z2136,(R Z5841 u112 112),Z2136,Z2136⟩,⟨(R u57 Z2949 57),Z7062,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z532 27),Z4154,(R Z7710 u119 119),(R u27 Z532 27)⟩,⟨Z1500,(R Z5322 u22 22),Z1500,Z1500⟩,⟨Z2365,Z6150,Z2365,Z2365⟩,⟨Z3197,Z7162,Z3197,Z3197⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4380,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1629 u16 16),(R Z5479 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2641 u116 116) u119 119),Z6384,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,⟨Z3317,(R Z7270 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z1068 u5 5),(R Z4564 u112 112),(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u101 Z1889 101),Z5597,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2805,Z6530,Z2805,Z2805⟩,⟨Z3591,(R Z7495 u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u76 76),Z3854,Z7635,(R (R (R u68 Z193 68) u72 72) u76 76)⟩,⟨(R u27 Z1367 27),(R Z5052 u76 76),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2181,Z5861,Z2181,Z2181⟩,⟨(R u121 Z2981 121),(R Z7095 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4212,(R Z7739 u119 119),(R Z640 u5 5)⟩,⟨Z1527,Z5376,Z1527,Z1527⟩,⟨Z2395,Z6186,Z2395,Z2395⟩,⟨Z3220,Z7187,Z3220,Z3220⟩⟩,⟨⟨(R Z908 u22 22),Z4426,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5503 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2659 52),(R Z6417 u85 85),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3378,(R Z7322 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z1164,Z4614,Z1164,Z1164⟩,⟨(R u101 Z1933 101),Z5649,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2865 52),Z6566,(R u52 Z2865 52),(R u52 Z2865 52)⟩,⟨Z3637,Z7516,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7523,(R u1 Z5 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4632,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1958,Z5659,Z1958,Z1958⟩,⟨(R u52 Z2871 52),Z6590,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u8 Z305 8),Z3864,Z7642,(R u8 Z305 8)⟩,⟨(R u91 Z1378 91),(R Z5089 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),Z5866,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7101 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z648,Z4244,(R Z7746 u119 119),Z648⟩,⟨Z1534,Z5404,Z1534,Z1534⟩,⟨Z2406,Z6201,Z2406,Z2406⟩,⟨Z3247,Z7207,Z3247,Z3247⟩⟩,⟨⟨Z916,(R Z4442 u112 112),Z916,Z916⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5510,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2664 52),(R Z6438 u85 85),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3390,(R Z7331 u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7555 u119 119),(R u65 Z25 65)⟩,⟨Z1228,Z4674,Z1228,Z1228⟩,⟨(R u101 Z1999 101),(R Z5737 u112 112),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2909 u119 119),Z6626,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4056 u76 76),Z7664,(R u1 Z415 1)⟩,⟨(R u27 Z1398 27),Z5125,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z5950,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z7120,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u6 Z691 6),(R Z4316 u22 22),(R Z7785 u119 119),(R u6 Z691 6)⟩,⟨Z1550,(R Z5433 u22 22),Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z6257,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3274,Z7229,Z3274,Z3274⟩⟩,⟨⟨(R u27 Z941 27),Z4492,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,Z5549,Z1791,Z1791⟩,⟨(R u101 Z2732 101),Z6460,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3446,Z7352,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7580 u85 85),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4714,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),Z5778,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),Z7047,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z484,(R Z4114 u76 76),Z7694,Z484⟩,⟨Z1467,Z5187,Z1467,Z1467⟩,⟨Z2333,Z6130,Z2333,Z2333⟩,⟨Z3180,Z7142,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z753 80),(R Z4355 u22 22),(R Z7835 u119 119),(R u80 Z753 80)⟩,⟨(R u91 Z1590 91),(R Z5462 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2586,Z6362,Z2586,Z2586⟩,⟨Z3297,Z7252,Z3297,Z3297⟩⟩,⟨⟨(R u68 Z1018 68),Z4532,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u108 Z1855 108),Z5579,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2792,Z6496,Z2792,Z2792⟩,⟨Z3536,Z7376,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3821,(R Z7609 u85 85),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1350,(R (R Z4962 u22 22) u76 76),Z1350,Z1350⟩,⟨Z2150,(R Z5848 u112 112),Z2150,Z2150⟩,⟨(R u57 Z2954 57),(R Z7082 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4168,Z7722,(R u91 Z558 91)⟩,⟨Z1507,Z5330,Z1507,Z1507⟩,⟨(R Z2379 u112 112),(R Z6161 u119 119),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3202,Z7171,Z3202,Z3202⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z4398,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u80 Z1640 80),(R (R Z5490 u22 22) u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2648 52),Z6397,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3326,(R Z7285 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4578,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1894 101),Z5604,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2827,Z6540,Z2827,Z2827⟩,⟨Z3613,Z7501,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3656,(R Z7529 u119 119),(R u1 Z10 1)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z4650 u112 112),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z1962 37),(R Z5689 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2875,Z6605,Z2875,Z2875⟩⟩,⟨⟨Z346,Z3874,Z7647,Z346⟩,⟨(R u91 Z1382 91),(R (R Z5095 u22 22) u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2222,Z5872,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7106 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4260,(R Z7757 u119 119),Z669⟩,⟨Z1538,Z5412,Z1538,Z1538⟩,⟨(R Z2430 u112 112),Z6222,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨(R Z3262 u119 119),(R Z7213 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z922,Z4452,Z922,Z922⟩,⟨(R Z1734 u38 38),Z5519,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2668 52),(R (R Z6444 u85 85) u119 119),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3412,Z7335,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7564 u119 119),(R u65 Z29 65)⟩,⟨Z1234,Z4682,Z1234,Z1234⟩,⟨(R u8 Z2031 8),Z5745,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u57 Z2917 57),(R Z6701 u119 119),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4074 u76 76),(R Z7676 u119 119),(R u65 Z441 65)⟩,⟨(R u27 Z1402 27),Z5146,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6105,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),(R Z7126 u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z703,(R Z4326 u22 22),(R Z7794 u119 119),Z703⟩,⟨(R u27 Z1554 27),(R Z5438 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z6269,Z2541,Z2541⟩,⟨Z3278,(R Z7236 u119 119),Z3278,Z3278⟩⟩,⟨⟨(R u91 Z970 91),Z4502,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,(R Z5566 u112 112),Z1815,Z1815⟩,⟨Z2764,Z6469,Z2764,Z2764⟩,⟨Z3488,Z7357,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7589 u85 85),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4722,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2109 121),Z5784,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2941 121),Z7052,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4132 u22 22),Z7700,(R Z508 u76 76)⟩,⟨Z1477,Z5191,Z1477,Z1477⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨Z3187,Z7147,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z758 80),(R Z4362 u22 22),(R Z7848 u119 119),(R u80 Z758 80)⟩,⟨(R u91 Z1597 91),(R Z5468 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u116 116),Z6370,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3305,Z7259,Z3305,Z3305⟩⟩,⟨⟨(R u68 Z1029 68),Z4540,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1878 37),Z5587,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2798,Z6504,Z2798,Z2798⟩,⟨Z3566,(R Z7395 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3825,(R Z7620 u85 85),(R u68 Z177 68)⟩,⟨Z1355,(R Z5000 u76 76),Z1355,Z1355⟩,⟨(R u108 Z2157 108),(R Z5852 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2974 121),Z7086,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4182,(R Z7730 u119 119),(R (R Z589 u4 4) u44 44)⟩,⟨Z1516,Z5337,Z1516,Z1516⟩,⟨Z2383,Z6166,Z2383,Z2383⟩,⟨Z3206,Z7177,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z866 65),Z4408,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1646 80),(R Z5494 u22 22),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2652 52),(R Z6404 u85 85),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3339,Z7308,Z3339,Z3339⟩⟩,⟨⟨(R Z1147 u70 70),Z4592,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1898 101),(R Z5634 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2832,Z6552,Z2832,Z2832⟩,⟨Z3617,Z7506,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,Z7536,(R u1 Z17 1)⟩,⟨Z1208,(R Z4658 u112 112),Z1208,Z1208⟩,⟨(R u37 Z1972 37),Z5702,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2883,Z6610,Z2883,Z2883⟩⟩,⟨⟨(R Z350 u72 72),Z3880,Z7652,(R Z350 u72 72)⟩,⟨(R u91 Z1388 91),(R Z5099 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2263 108),Z5898,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),Z7110,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z677,Z4290,Z7767,Z677⟩,⟨Z1542,(R Z5421 u22 22),Z1542,Z1542⟩,⟨Z2437,Z6238,Z2437,Z2437⟩,⟨Z3266,(R Z7217 u85 85),Z3266,Z3266⟩⟩,⟨⟨Z928,Z4462,Z928,Z928⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨Z2700,Z6450,Z2700,Z2700⟩,⟨Z3433,(R Z7341 u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3743,(R Z7568 u85 85),(R u65 Z33 65)⟩,⟨Z1242,Z4690,Z1242,Z1242⟩,⟨(R (R Z2061 u72 72) u112 112),Z5750,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,⟨(R u57 Z2929 57),Z7037,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z455,(R Z4092 u76 76),Z7681,Z455⟩,⟨(R u91 Z1422 91),Z5171,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R Z6117 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),Z7131,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4340 u22 22),(R Z7806 u119 119),(R u80 Z713 80)⟩,⟨(R u27 Z1564 27),(R Z5443 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2555 52),(R Z6288 u119 119),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3282,Z7242,Z3282,Z3282⟩⟩,⟨⟨(R u91 Z979 91),Z4510,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 Z1821 52),(R Z5570 u112 112),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6476,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3510,Z7364,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R (R Z7595 u85 85) u119 119),(R u1 Z99 1)⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨Z2124,Z5828,Z2124,Z2124⟩,⟨(R u121 Z2945 121),Z7058,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,Z4142,Z7706,Z512⟩,⟨Z1496,Z5303,Z1496,Z1496⟩,⟨(R Z2351 u38 38),Z6145,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z7158,Z3194,Z3194⟩⟩,⟨⟨Z768,Z4370,Z768,Z768⟩,⟨Z1621,(R (R Z5474 u22 22) u112 112),Z1621,Z1621⟩,⟨Z2594,Z6380,Z2594,Z2594⟩,⟨(R Z3314 u112 112),Z7266,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R (R Z1065 u5 5) u22 22),Z4548,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R u37 Z1883 37),Z5593,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2802,(R Z6525 u119 119),Z2802,Z2802⟩,⟨Z3572,(R Z7490 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3835,(R (R Z7632 u85 85) u119 119),(R (R u68 Z190 68) u72 72)⟩,⟨(R u27 Z1362 27),(R (R Z5038 u76 76) u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2162,Z5858,Z2162,Z2162⟩,⟨(R u121 Z2978 121),Z7092,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,(R Z4196 u22 22),Z7735,Z621⟩,⟨(R Z1524 u22 22),Z5341,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2388,Z6180,Z2388,Z2388⟩,⟨Z3210,Z7182,Z3210,Z3210⟩⟩,⟨⟨(R Z904 u22 22),Z4416,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u80 Z1651 80),(R Z5498 u22 22),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2656 52),(R Z6412 u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3373,Z7317,Z3373,Z3373⟩⟩,⟨⟨Z1155,Z4600,Z1155,Z1155⟩,⟨(R u101 Z1903 101),Z5645,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2862,(R Z6562 u119 119),Z2862,Z2862⟩,⟨Z3632,Z7511,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7544 u119 119),(R u65 Z21 65)⟩,⟨Z1219,(R Z4666 u112 112),Z1219,Z1219⟩,⟨(R u101 Z1986 101),(R Z5732 u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2905,(R Z6621 u119 119),Z2905,Z2905⟩⟩,⟨⟨(R u8 Z363 8),Z3885,(R Z7658 u119 119),(R u8 Z363 8)⟩,⟨(R u91 Z1393 91),Z5111,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u108 (R Z2274 u76 76) 108) u112 112),Z5918,(R (R u108 (R Z2274 u76 76) 108) u112 112),(R (R u108 (R Z2274 u76 76) 108) u112 112)⟩,⟨(R u57 Z3106 57),(R Z7116 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z681,Z4304,(R Z7774 u119 119),Z681⟩,⟨Z1546,(R Z5428 u22 22),Z1546,Z1546⟩,⟨(R (R Z2457 u16 16) u44 44),Z6246,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3270,(R Z7224 u85 85),Z3270,Z3270⟩⟩,⟨⟨Z933,Z4478,Z933,Z933⟩,⟨Z1773,(R Z5544 u112 112),Z1773,Z1773⟩,⟨(R u37 Z2714 37),Z6456,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3439,Z7347,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3752,(R Z7575 u85 85),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1251 u72 72),Z4704,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u57 Z2067 57),(R Z5770 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z7042,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z471,(R Z4100 u76 76),Z7688,Z471⟩,⟨(R u91 Z1429 91),(R Z5177 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2325,Z6124,Z2325,Z2325⟩,⟨Z3173,Z7136,Z3173,Z3173⟩⟩,⟨⟨Z739,(R Z4348 u22 22),Z7811,Z739⟩,⟨(R u91 Z1580 91),(R Z5454 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z6353,Z2574,Z2574⟩,⟨Z3291,Z7247,Z3291,Z3291⟩⟩,⟨⟨Z989,Z4524,Z989,Z989⟩,⟨(R u108 Z1846 108),Z5575,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2784,(R Z6486 u119 119),Z2784,Z2784⟩,⟨Z3521,Z7371,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3816,(R Z7602 u85 85),(R Z113 u4 4)⟩,⟨Z1331,(R Z4948 u76 76),Z1331,Z1331⟩,⟨(R Z2140 u44 44),(R Z5842 u112 112),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2950 57),Z7063,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4156,Z7711,(R u91 Z550 91)⟩,⟨Z1501,(R Z5323 u22 22),Z1501,Z1501⟩,⟨Z2374,Z6157,Z2374,Z2374⟩,⟨Z3198,Z7164,Z3198,Z3198⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4386,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R Z1630 u16 16),(R Z5480 u22 22),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6390,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3319,Z7271,Z3319,Z3319⟩⟩,⟨⟨Z1132,Z4568,Z1132,Z1132⟩,⟨(R u101 Z1890 101),Z5598,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2811,Z6532,Z2811,Z2811⟩,⟨Z3598,(R Z7496 u85 85),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3858,Z7637,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1368 27),(R Z5058 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2193 u44 44),Z5862,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),(R Z7096 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4220,Z7740,(R Z642 u5 5)⟩,⟨Z1528,Z5377,Z1528,Z1528⟩,⟨Z2398,Z6189,Z2398,Z2398⟩,⟨Z3233,(R Z7202 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z909 u22 22),Z4428,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5504 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2660 52),(R Z6418 u85 85),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3380,(R Z7323 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z1173,Z4616,Z1173,Z1173⟩,⟨(R u101 Z1934 101),Z5655,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2866 52),Z6569,(R u52 Z2866 52),(R u52 Z2866 52)⟩,⟨Z3639,Z7517,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7525,(R u1 Z6 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4640,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u37 Z1959 37),Z5662,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u52 Z2872 52),(R Z6593 u119 119),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u8 Z306 8),Z3866,Z7643,(R u8 Z306 8)⟩,⟨(R u91 Z1379 91),(R Z5090 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2201 108),Z5869,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7102 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4248,Z7747,Z665⟩,⟨Z1535,Z5405,Z1535,Z1535⟩,⟨Z2425,Z6202,Z2425,Z2425⟩,⟨(R Z3258 u119 119),Z7209,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z918,(R Z4444 u112 112),Z918,Z918⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u52 Z2665 52),(R Z6440 u85 85),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3394,Z7332,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,Z7558,(R u65 Z26 65)⟩,⟨Z1229,Z4676,Z1229,Z1229⟩,⟨(R Z2009 u119 119),Z5739,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R (R Z2910 u116 116) u119 119),Z6628,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4064 u22 22) u76 76),(R Z7665 u119 119),(R u1 Z417 1)⟩,⟨(R u27 Z1399 27),Z5127,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z6101,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7122,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z698 80),(R Z4320 u22 22),Z7786,(R u80 Z698 80)⟩,⟨Z1551,(R Z5434 u22 22),Z1551,Z1551⟩,⟨(R u121 Z2523 121),Z6261,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3275,Z7230,Z3275,Z3275⟩⟩,⟨⟨(R u27 Z954 27),Z4496,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z5550,Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z6461,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3447,Z7353,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3760,(R (R Z7586 u85 85) u119 119),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4716,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2100 121),Z5779,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),Z7048,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z504,(R Z4116 u76 76),(R Z7695 u119 119),Z504⟩,⟨Z1469,Z5188,Z1469,Z1469⟩,⟨Z2335,Z6132,Z2335,Z2335⟩,⟨Z3181,(R Z7143 u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u80 Z754 80),(R Z4356 u22 22),(R Z7840 u119 119),(R u80 Z754 80)⟩,⟨(R u91 Z1591 91),(R Z5463 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2587,Z6364,Z2587,Z2587⟩,⟨Z3299,Z7254,Z3299,Z3299⟩⟩,⟨⟨(R u68 Z1021 68),Z4534,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1857 68),Z5580,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2794,Z6497,Z2794,Z2794⟩,⟨Z3545,Z7385,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3822,(R (R Z7610 u85 85) u119 119),(R u65 Z125 65)⟩,⟨Z1351,(R Z4975 u76 76),Z1351,Z1351⟩,⟨(R u108 Z2154 108),(R Z5849 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2955 57),Z7083,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z560 u76 76),Z4176,Z7724,(R Z560 u76 76)⟩,⟨Z1510,Z5331,Z1510,Z1510⟩,⟨Z2380,(R Z6162 u119 119),Z2380,Z2380⟩,⟨Z3203,(R Z7172 u119 119),Z3203,Z3203⟩⟩,⟨⟨Z830,Z4400,Z830,Z830⟩,⟨(R u80 Z1642 80),(R (R Z5491 u22 22) u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2649 52),Z6400,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3327,(R Z7290 u119 119),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4580,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1895 101),Z5606,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2829,Z6546,Z2829,Z2829⟩,⟨Z3614,Z7502,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,Z7530,(R u1 Z11 1)⟩,⟨Z1201,(R Z4652 u112 112),Z1201,Z1201⟩,⟨(R u37 Z1969 37),(R Z5691 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u52 Z2876 52),Z6606,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3875,Z7649,(R Z347 u72 72)⟩,⟨(R u91 Z1383 91),(R Z5096 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2251 108),Z5882,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3052,Z7107,Z3052,Z3052⟩⟩,⟨⟨Z670,Z4272,Z7760,Z670⟩,⟨Z1539,Z5413,Z1539,Z1539⟩,⟨(R Z2431 u112 112),Z6224,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨(R Z3263 u119 119),Z7214,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z924,Z4456,Z924,Z924⟩,⟨(R Z1735 u38 38),Z5521,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2669 52),(R Z6445 u85 85),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3415,Z7337,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7565,(R u65 Z30 65)⟩,⟨Z1236,Z4684,Z1236,Z1236⟩,⟨(R Z2032 u38 38),Z5747,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2918 57),Z6706,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4078 u76 76),Z7677,(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),Z5153,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6106,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),Z7127,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z704,(R Z4328 u22 22),(R Z7796 u119 119),Z704⟩,⟨(R u27 Z1558 27),(R Z5439 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2544 52),Z6284,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3279,Z7237,Z3279,Z3279⟩⟩,⟨⟨(R u91 Z971 91),Z4504,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,(R Z5567 u112 112),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6472,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7591 u85 85),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4724,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,Z5785,Z2112,Z2112⟩,⟨(R u121 Z2942 121),Z7054,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z509 u76 76),Z4136,Z7702,(R Z509 u76 76)⟩,⟨Z1483,Z5192,Z1483,Z1483⟩,⟨Z2345,Z6137,Z2345,Z2345⟩,⟨Z3188,Z7149,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z759 80),(R Z4364 u22 22),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1598 91),(R Z5469 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u116 116),Z6372,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3308,Z7260,Z3308,Z3308⟩⟩,⟨⟨(R u68 Z1032 68),Z4542,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1879 37),Z5588,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2799,Z6509,Z2799,Z2799⟩,⟨Z3568,Z7396,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3829,(R (R Z7621 u85 85) u119 119),(R u68 Z183 68)⟩,⟨Z1356,(R Z5016 u76 76),Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z5853,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2975 121),Z7087,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4184,Z7731,(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1519,Z5338,Z1519,Z1519⟩,⟨Z2385,Z6169,Z2385,Z2385⟩,⟨Z3207,Z7178,Z3207,Z3207⟩⟩,⟨⟨Z883,Z4410,Z883,Z883⟩,⟨Z1647,(R Z5495 u22 22),Z1647,Z1647⟩,⟨(R u52 Z2653 52),(R Z6405 u85 85),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3341,Z7310,Z3341,Z3341⟩⟩,⟨⟨Z1148,(R Z4594 u112 112),Z1148,Z1148⟩,⟨(R u101 Z1899 101),(R Z5636 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2859,Z6558,Z2859,Z2859⟩,⟨Z3618,Z7507,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,Z7540,(R (R u1 Z18 1) u5 5)⟩,⟨(R u8 Z1209 8),(R Z4660 u112 112),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1973 37),Z5703,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2899,Z6612,Z2899,Z2899⟩⟩,⟨⟨Z352,Z3881,Z7654,Z352⟩,⟨(R u91 Z1389 91),(R Z5100 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 (R Z2271 u76 76) 108) u112 112),(R Z5902 u85 85),(R (R u108 (R Z2271 u76 76) 108) u112 112),(R (R u108 (R Z2271 u76 76) 108) u112 112)⟩,⟨(R u108 Z3097 108),Z7112,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z678,Z4292,Z7770,Z678⟩,⟨Z1543,(R Z5425 u22 22),Z1543,Z1543⟩,⟨Z2438,Z6240,Z2438,Z2438⟩,⟨Z3267,(R Z7218 u85 85),Z3267,Z3267⟩⟩,⟨⟨Z930,Z4464,Z930,Z930⟩,⟨Z1762,Z5538,Z1762,Z1762⟩,⟨(R u37 Z2703 37),Z6452,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3434,Z7342,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R Z7570 u85 85),(R u65 Z34 65)⟩,⟨Z1245,Z4692,Z1245,Z1245⟩,⟨(R (R Z2062 u72 72) u112 112),Z5751,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,⟨(R u121 Z2930 121),Z7039,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z459,(R (R Z4094 u76 76) u112 112),(R Z7685 u119 119),Z459⟩,⟨(R u91 Z1424 91),(R Z5174 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),(R Z6118 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z7132,Z3155,Z3155⟩⟩,⟨⟨Z716,(R (R Z4342 u22 22) u112 112),Z7807,Z716⟩,⟨(R u27 Z1566 27),(R Z5448 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2557 52),Z6291,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3283,Z7243,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z980 91),Z4512,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1824 52),Z5572,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6482,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3512,Z7365,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R Z7596 u85 85),(R u1 Z100 1)⟩,⟨Z1324,Z4732,Z1324,Z1324⟩,⟨Z2134,(R Z5839 u112 112),Z2134,Z2134⟩,⟨Z2946,Z7059,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z518 27),Z4144,Z7707,(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),(R Z5313 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2353 u38 38),Z6146,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,Z7160,Z3195,Z3195⟩⟩,⟨⟨Z776,Z4372,Z776,Z776⟩,⟨(R Z1627 u16 16),(R Z5475 u22 22),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 Z2600 52),Z6381,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨(R Z3315 u112 112),Z7267,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R (R Z1066 u5 5) u22 22),Z4550,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u37 Z1885 37),Z5594,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,(R Z6526 u119 119),Z2803,Z2803⟩,⟨Z3575,(R Z7491 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),Z3837,Z7633,(R (R u68 Z191 68) u76 76)⟩,⟨(R u27 Z1363 27),(R Z5043 u76 76),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2168,Z5859,Z2168,Z2168⟩,⟨(R u121 Z2979 121),(R Z7093 u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z628,Z4202,Z7736,Z628⟩,⟨(R Z1525 u22 22),Z5350,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2389,(R Z6181 u85 85),Z2389,Z2389⟩,⟨Z3211,Z7183,Z3211,Z3211⟩⟩,⟨⟨(R Z905 u22 22),Z4420,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u80 Z1652 80),(R Z5499 u22 22),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 Z2657 52),(R Z6413 u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3375,Z7319,Z3375,Z3375⟩⟩,⟨⟨Z1158,Z4608,Z1158,Z1158⟩,⟨(R u101 Z1904 101),Z5647,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2863,(R Z6563 u119 119),Z2863,Z2863⟩,⟨Z3633,Z7512,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7545,(R u65 Z22 65)⟩,⟨(R u8 Z1220 8),(R Z4668 u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1988 101),(R Z5734 u112 112),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R Z2906 u116 116) u119 119),(R Z6622 u119 119),(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z3891,Z7659,(R u8 (R u6 Z369 6) 8)⟩,⟨Z1394,Z5115,Z1394,Z1394⟩,⟨(R (R u108 (R Z2275 u76 76) 108) u112 112),Z5922,(R (R u108 (R Z2275 u76 76) 108) u112 112),(R (R u108 (R Z2275 u76 76) 108) u112 112)⟩,⟨(R u57 Z3112 57),Z7117,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u6 Z688 6),Z4308,Z7775,(R u6 Z688 6)⟩,⟨Z1547,(R Z5430 u22 22),Z1547,Z1547⟩,⟨(R (R Z2458 u16 16) u44 44),Z6248,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3271,(R (R Z7225 u85 85) u119 119),Z3271,Z3271⟩⟩,⟨⟨Z934,(R Z4486 u112 112),Z934,Z934⟩,⟨Z1786,Z5545,Z1786,Z1786⟩,⟨(R u37 Z2716 37),Z6457,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3441,Z7348,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3754,(R (R Z7576 u85 85) u119 119),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1252 u72 72),Z4708,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u57 Z2070 57),Z5774,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2934 121),Z7043,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z472,(R Z4104 u76 76),Z7689,Z472⟩,⟨(R Z1446 u76 76),Z5179,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨Z2329,Z6125,Z2329,Z2329⟩,⟨Z3174,Z7137,Z3174,Z3174⟩⟩,⟨⟨(R Z749 u16 16),(R Z4350 u22 22),(R Z7815 u119 119),(R Z749 u16 16)⟩,⟨(R u91 Z1584 91),(R (R Z5457 u22 22) u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,Z6354,Z2577,Z2577⟩,⟨Z3292,Z7248,Z3292,Z3292⟩⟩,⟨⟨(R u52 Z1002 52),(R Z4526 u112 112),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2786,(R Z6488 u119 119),Z2786,Z2786⟩,⟨Z3522,Z7372,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3817,(R (R Z7603 u85 85) u119 119),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1344,(R (R Z4955 u22 22) u76 76),Z1344,Z1344⟩,⟨(R u108 Z2144 108),(R Z5843 u112 112),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2951 57),Z7065,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4162 u112 112),Z7718,(R u91 Z554 91)⟩,⟨Z1503,Z5327,Z1503,Z1503⟩,⟨(R Z2376 u112 112),Z6158,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3199,(R Z7165 u119 119),Z3199,Z3199⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4392,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R Z1631 u16 16),(R Z5484 u22 22),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2644 u116 116),Z6392,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩,⟨⟨Z1134,Z4572,Z1134,Z1134⟩,⟨(R u101 Z1891 101),(R Z5601 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2813,Z6534,Z2813,Z2813⟩,⟨Z3601,(R Z7498 u85 85),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3860,Z7638,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1369 27),Z5069,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2194 u44 44),Z5863,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7097 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4228 u112 112),Z7742,(R Z643 u5 5)⟩,⟨Z1529,Z5378,Z1529,Z1529⟩,⟨Z2401,Z6194,Z2401,Z2401⟩,⟨Z3234,Z7203,Z3234,Z3234⟩⟩,⟨⟨Z910,Z4434,Z910,Z910⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5505 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2661 52),(R Z6420 u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3382,(R Z7324 u85 85),Z3382,Z3382⟩⟩,⟨⟨Z1180,Z4620,Z1180,Z1180⟩,⟨(R u101 Z1936 101),(R Z5656 u112 112),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2867,Z6570,Z2867,Z2867⟩,⟨Z3641,Z7519,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7526,(R u1 Z7 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4644,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 Z1960 37),Z5670,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2873,(R Z6594 u119 119),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z308 8),Z3868,Z7644,(R u8 Z308 8)⟩,⟨(R u91 Z1380 91),(R Z5091 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2203 108),Z5870,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7104 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4252,Z7754,Z666⟩,⟨Z1536,Z5408,Z1536,Z1536⟩,⟨Z2427,Z6204,Z2427,Z2427⟩,⟨(R Z3259 u119 119),Z7210,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z920,Z4446,Z920,Z920⟩,⟨Z1726,Z5515,Z1726,Z1726⟩,⟨(R u52 Z2666 52),(R (R Z6441 u85 85) u119 119),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3395,Z7333,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7559 u119 119),(R u65 Z27 65)⟩,⟨Z1231,Z4678,Z1231,Z1231⟩,⟨Z2011,Z5741,Z2011,Z2011⟩,⟨(R Z2911 u116 116),Z6653,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4068 u76 76),Z7666,(R u65 Z434 65)⟩,⟨(R u27 Z1400 27),Z5136,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2299,Z6102,Z2299,Z2299⟩,⟨(R u121 Z3137 121),Z7123,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4322 u22 22),Z7788,(R u80 Z700 80)⟩,⟨Z1552,(R (R Z5436 u22 22) u112 112),Z1552,Z1552⟩,⟨(R u121 Z2529 121),Z6262,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,Z7232,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z964 91),Z4498,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,(R Z5552 u112 112),Z1813,Z1813⟩,⟨Z2753,Z6462,Z2753,Z2753⟩,⟨Z3449,Z7354,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R Z7587 u85 85),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4718,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2102 121),Z5780,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),Z7050,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4120 u76 76),Z7696,(R Z506 u76 76)⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨Z2336,Z6133,Z2336,Z2336⟩,⟨Z3183,Z7144,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z755 80),(R Z4358 u22 22),(R Z7842 u119 119),(R u80 Z755 80)⟩,⟨(R u91 Z1592 91),(R (R Z5466 u22 22) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u116 116),Z6365,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3301,(R Z7255 u119 119),Z3301,Z3301⟩⟩,⟨⟨Z1026,Z4536,Z1026,Z1026⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5582,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2796,Z6498,Z2796,Z2796⟩,⟨Z3563,(R Z7386 u119 119),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7611 u85 85),(R u65 Z126 65)⟩,⟨Z1353,(R Z4979 u76 76),Z1353,Z1353⟩,⟨(R u108 Z2155 108),(R Z5850 u112 112),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2956 57),Z7084,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4178,(R Z7725 u119 119),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1512,Z5334,Z1512,Z1512⟩,⟨(R Z2381 u112 112),(R Z6164 u119 119),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3204,(R Z7175 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z836 1),Z4402,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1643,(R (R Z5492 u22 22) u112 112),Z1643,Z1643⟩,⟨(R u52 Z2650 52),(R Z6401 u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3331,(R Z7292 u119 119),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4584,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1896 101),Z5613,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2830,Z6548,Z2830,Z2830⟩,⟨Z3615,Z7503,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7531,(R u1 Z15 1)⟩,⟨Z1206,(R Z4654 u112 112),Z1206,Z1206⟩,⟨(R u37 Z1970 37),Z5698,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u52 Z2877 52),Z6608,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3876,(R Z7650 u119 119),(R Z348 u72 72)⟩,⟨(R u91 Z1384 91),(R Z5097 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2252 108),Z5883,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3075 u44 44),Z7108,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z671,Z4280,(R Z7761 u119 119),Z671⟩,⟨Z1540,(R Z5419 u22 22),Z1540,Z1540⟩,⟨(R Z2432 u112 112),(R Z6225 u119 119),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3264,(R Z7215 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z925,Z4458,Z925,Z925⟩,⟨(R Z1737 u38 38),Z5532,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2670 52),(R Z6446 u85 85),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3417,Z7338,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7566 u119 119),(R u65 Z31 65)⟩,⟨Z1238,Z4686,Z1238,Z1238⟩,⟨(R (R Z2059 u72 72) u112 112),Z5748,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u57 Z2925 57),(R Z6710 u119 119),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4080 u76 76),Z7679,(R u65 Z447 65)⟩,⟨(R u27 Z1404 27),Z5161,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6113,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z7128,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4331 u22 22),Z7803,(R u80 Z709 80)⟩,⟨(R u27 Z1559 27),(R Z5441 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2553 52),(R Z6285 u119 119),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3280,Z7238,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z973 91),Z4506,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,(R Z5568 u112 112),Z1818,Z1818⟩,⟨(R (R Z2776 u22 22) u38 38),Z6473,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3495,(R Z7360 u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R Z7592 u85 85),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4726,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,(R Z5798 u112 112),Z2117,Z2117⟩,⟨(R u121 Z2943 121),Z7056,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z510,Z4138,(R Z7703 u119 119),Z510⟩,⟨(R Z1494 u85 85),(R Z5216 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨Z3192,(R Z7150 u119 119),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z760 80),(R Z4366 u22 22),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1606,(R Z5470 u22 22),Z1606,Z1606⟩,⟨Z2592,Z6377,Z2592,Z2592⟩,⟨(R Z3311 u112 112),Z7262,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R Z1037 u116 116),Z4544,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1880 37),Z5590,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,Z6513,Z2800,Z2800⟩,⟨Z3569,(R Z7397 u119 119),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z3830,(R Z7622 u85 85),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨Z1357,(R Z5017 u76 76),Z1357,Z1357⟩,⟨(R u108 Z2159 108),Z5854,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2976 121),Z7089,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4188,(R Z7732 u119 119),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R Z1521 u22 22),Z5339,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2386,Z6177,Z2386,Z2386⟩,⟨Z3208,Z7179,Z3208,Z3208⟩⟩,⟨⟨Z892,Z4412,Z892,Z892⟩,⟨(R u80 Z1648 80),(R Z5496 u22 22),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2654 52),(R Z6406 u85 85),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3343,Z7312,Z3343,Z3343⟩⟩,⟨⟨Z1151,(R Z4596 u112 112),Z1151,Z1151⟩,⟨(R u101 Z1901 101),Z5639,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2860 52),Z6560,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3619,Z7509,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7541,(R u65 Z19 65)⟩,⟨(R u8 Z1211 8),(R Z4662 u112 112),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1974 37),Z5704,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2900,Z6618,Z2900,Z2900⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z3882,Z7655,(R u8 (R u6 Z356 6) 8)⟩,⟨(R u91 Z1390 91),(R Z5101 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 (R Z2272 u76 76) 108) u112 112),Z5906,(R (R u108 (R Z2272 u76 76) 108) u112 112),(R (R u108 (R Z2272 u76 76) 108) u112 112)⟩,⟨(R Z3100 u116 116),Z7113,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u6 Z679 6),Z4296,Z7771,(R u6 Z679 6)⟩,⟨Z1544,(R Z5426 u22 22),Z1544,Z1544⟩,⟨Z2443,(R Z6241 u85 85),Z2443,Z2443⟩,⟨Z3268,(R Z7219 u85 85),Z3268,Z3268⟩⟩,⟨⟨Z931,Z4468,Z931,Z931⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨(R u37 Z2710 37),Z6453,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3436,Z7343,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3749,(R Z7572 u85 85),Z35⟩,⟨(R Z1248 u72 72),Z4696,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2063 u72 72) u112 112),Z5752,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,⟨(R u121 Z2931 121),(R Z7040 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z463,(R (R Z4096 u76 76) u112 112),Z7686,Z463⟩,⟨(R u91 Z1425 91),(R Z5175 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z6121,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,Z7134,Z3158,Z3158⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4344 u22 22) u112 112),Z7809,(R Z722 u70 70)⟩,⟨(R u27 Z1571 27),(R Z5452 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,(R Z6349 u85 85),Z2560,Z2560⟩,⟨Z3284,Z7245,Z3284,Z3284⟩⟩,⟨⟨(R u91 Z982 91),Z4516,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1830 52),Z5573,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2780,Z6484,Z2780,Z2780⟩,⟨Z3517,Z7367,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R Z7597 u85 85),(R u1 Z101 1)⟩,⟨Z1329,(R Z4917 u76 76),Z1329,Z1329⟩,⟨Z2135,(R Z5840 u112 112),Z2135,Z2135⟩,⟨(R u57 Z2947 57),Z7060,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4148,Z7709,(R u27 Z522 27)⟩,⟨(R Z1499 u85 85),(R Z5321 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2354 u38 38),Z6148,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,(R Z7161 u119 119),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z806 80),Z4374,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1628,(R Z5477 u22 22),Z1628,Z1628⟩,⟨Z2636,Z6382,Z2636,Z2636⟩,⟨(R Z3316 u112 112),Z7269,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z1067 u5 5) u22 22),Z4552,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5596,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2804,(R Z6528 u119 119),Z2804,Z2804⟩,⟨Z3589,(R Z7493 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u76 76),Z3841,Z7634,(R (R (R u68 Z192 68) u72 72) u76 76)⟩,⟨(R u27 Z1365 27),(R Z5047 u76 76),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,Z5860,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7094,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4206,Z7738,(R Z639 u5 5)⟩,⟨(R Z1526 u22 22),Z5361,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2392,Z6185,Z2392,Z2392⟩,⟨Z3219,(R Z7186 u119 119),Z3219,Z3219⟩⟩,⟨⟨(R Z906 u22 22),Z4422,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1654,(R Z5502 u22 22),Z1654,Z1654⟩,⟨(R u52 Z2658 52),(R Z6414 u85 85),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3376,(R Z7320 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z1161,Z4612,Z1161,Z1161⟩,⟨(R u101 Z1932 101),Z5648,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u52 Z2864 52),(R Z6564 u119 119),(R u52 Z2864 52),(R u52 Z2864 52)⟩,⟨Z3635,Z7514,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,Z7552,(R u65 Z23 65)⟩,⟨(R u8 Z1221 8),(R Z4670 u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z1995 101),(R Z5735 u112 112),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2907 u116 116) u119 119),(R Z6624 u119 119),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z3951,Z7661,(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨(R u27 Z1395 27),Z5116,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z5934,Z2276,Z2276⟩,⟨(R u57 Z3117 57),Z7118,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u6 Z689 6),Z4312,Z7782,(R u6 Z689 6)⟩,⟨Z1548,(R Z5431 u22 22),Z1548,Z1548⟩,⟨(R Z2459 u16 16),Z6254,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3272,Z7227,Z3272,Z3272⟩⟩,⟨⟨Z935,(R Z4488 u112 112),Z935,Z935⟩,⟨Z1787,Z5546,Z1787,Z1787⟩,⟨(R u37 Z2719 37),Z6458,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3443,Z7350,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7578 u85 85),(R u1 Z43 1)⟩,⟨(R Z1253 u72 72),Z4710,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2086,Z5775,Z2086,Z2086⟩,⟨(R u121 Z2935 121),Z7044,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z475,(R Z4108 u76 76),Z7691,Z475⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨Z3178,Z7139,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z751 80),(R Z4352 u22 22),Z7816,(R u80 Z751 80)⟩,⟨(R u91 Z1585 91),(R Z5458 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z6355,Z2584,Z2584⟩,⟨Z3294,Z7249,Z3294,Z3294⟩⟩,⟨⟨(R Z1010 u4 4),(R Z4528 u112 112),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1851 68),Z5577,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2788,Z6490,Z2788,Z2788⟩,⟨Z3524,Z7374,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3818,(R Z7606 u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1345,(R (R (R Z4959 u22 22) u76 76) u112 112),Z1345,Z1345⟩,⟨(R u108 Z2145 108),(R Z5846 u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2952 57),(R Z7066 u119 119),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4164 u112 112),Z7720,(R u91 Z555 91)⟩,⟨Z1504,Z5328,Z1504,Z1504⟩,⟨(R Z2377 u112 112),Z6159,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3200,Z7166,Z3200,Z3200⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z4394 u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R Z1632 u16 16),(R (R Z5488 u22 22) u112 112),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6393 u119 119),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3323,Z7280,Z3323,Z3323⟩⟩,⟨⟨Z1136,Z4574,Z1136,Z1136⟩,⟨(R u101 Z1892 101),Z5602,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2815,Z6536,Z2815,Z2815⟩,⟨Z3602,(R (R Z7499 u85 85) u119 119),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z3861,Z7640,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u27 Z1372 27),Z5072,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2195 u44 44),Z5864,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7098 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4230,Z7743,(R Z644 u5 5)⟩,⟨Z1530,Z5379,Z1530,Z1530⟩,⟨Z2403,Z6196,Z2403,Z2403⟩,⟨Z3240,Z7205,Z3240,Z3240⟩⟩,⟨⟨Z911,Z4436,Z911,Z911⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5507 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),(R Z6425 u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3384,(R Z7327 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z1182,(R Z4624 u112 112),Z1182,Z1182⟩,⟨(R u101 Z1937 101),Z5657,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2868,Z6572,Z2868,Z2868⟩,⟨Z3642,Z7521,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35827 ok35827)
