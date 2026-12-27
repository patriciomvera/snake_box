import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s26346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (node (lf 10625612834976808796184) (lf 9371954881531346681884) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 811075) (lf 6936696422425988169736) (lf 811075) (lf 811075)) (node (lf 9224480056518695862450) (lf 107759387836452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 900803497552822404) (lf 1135014320024813612) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550774947) (lf 9372081021903331885156) (lf 12550774947) (lf 12550774947)) (node (lf 14966972615) (lf 76974404173836) (lf 14966972615) (lf 14966972615)) (node (lf 139104999932092) (lf 990900778263347270) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 5838725143) (lf 1117018065000661092) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 12013699092) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 846754802653691918) (lf 68725987057749) (lf 68725987057749)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 105564793733166) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187757) (lf 16577691740) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918533) (lf 10335158298) (lf 64328745918533) (lf 64328745918533)) (lf 3391829))) (node (node (node (lf 1597573) (lf 878300893584719896) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773784) (lf 8264952085320225423400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 56630687899719) (lf 107761266884616) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980549861) (lf 8590835748) (lf 16980549861) (lf 16980549861))) (node (node (lf 11544002701) (lf 1008913530995081268) (lf 11544002701) (lf 11544002701)) (node (lf 33538124849165) (lf 16577003528) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 122055186694156) (lf 51132995624981) (lf 51132995624981)) (lf 70927023611969)) (node (node (lf 88520954929301) (lf 109961363914776) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639449) (lf 10737836064) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 78072708431886) (lf 139103053717661) (lf 139103053717661)) (lf 3457321)) (node (node (lf 121506840682637) (lf 109964048269376) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905906333) (lf 120954869964892) (lf 139100905906333) (lf 139100905906333)) (node (lf 2040039) (lf 84670986174490) (lf 2040039) (lf 2040039)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 1008913529384468508) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 9372080988917983051816) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 74775381524488) (lf 13490512069) (lf 13490512069)) (node (lf 13872528070710259515448) (lf 120953527566384) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 963877535526600768) (lf 5570207763) (lf 5570207763)) (node (lf 26941189365801) (lf 98415686320140) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364884) (lf 666610817558544398) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211529)) (node (node (lf 85231410240267290920763402) (lf 138548935098396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622825) (lf 12013387812) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195679) (lf 81367081975828) (lf 123710025195679) (lf 123710025195679)) (lf 3424567)) (node (node (lf 52229017165839) (lf 138552827412566) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 8190984947447971807240) (lf 12953575611) (lf 12953575611)) (node (lf 8255283307) (lf 8117450185926272122912) (lf 8255283307) (lf 8255283307)) (lf 3211631))) (node (node (node (lf 4764852231) (lf 900827139132686376) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 9371954890327439704108) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695939) (lf 84671790792716) (lf 1695939) (lf 1695939)) (node (lf 9372081034554964132026) (lf 120959433146436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 83418980840616371656237060) (lf 1008922877850550356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466515) (lf 12013649934) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 78068547092494) (lf 8255152219) (lf 8255152219)) (lf 3326223)) (node (node (lf 15944730714125) (lf 125355600674856) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026805) (lf 13154803780) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 122055723565076) (lf 70925010313249) (lf 70925010313249)) (lf 3293509)) (node (node (lf 122608365592719) (lf 7084252369413516525592) (lf 122608365592719) (lf 122608365592719)) (node (lf 35737953509409) (lf 5682263782215928414216) (lf 35737953509409) (lf 35737953509409)) (node (lf 13503584176538181550126) (lf 103358119936036) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785)))) (node (node (node (node (lf 155655) (lf 13087703092) (lf 155655) (lf 155655)) (node (lf 10625756967207516209176) (lf 9372080982320913285148) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1859779) (lf 9127100424) (lf 1859779) (lf 1859779)) (node (lf 8121131093) (lf 108859033698340) (lf 8121131093) (lf 8121131093))) (node (node (lf 900812294652502148) (lf 900827139535339566) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 102266259734690) (lf 1112470480947937288) (lf 102266259734690) (lf 102266259734690)) (node (lf 15034073288) (lf 76973062094860) (lf 15034073288) (lf 15034073288)) (node (lf 70927023726687) (lf 14764834908) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10671546515) (lf 1135033563021803622) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 135799619026964) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 882783599672721422) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3178785)) (node (node (lf 103914654638235) (lf 125356003328046) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021045) (lf 2023532) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604253569890156580) (lf 107762474844186) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195229))) (node (node (node (lf 1335443) (lf 1008913529116033048) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 9371756729744811786280) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 122054918258696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547829) (lf 990899676335603760) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593097067773902854) (lf 1135006070465912884) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12684992653) (lf 999873890375589896) (lf 12684992653) (lf 12684992653)) (node (lf 64327135043605) (lf 990868891083964428) (lf 64327135043605) (lf 64327135043605)) (lf 70926620958785)) (node (node (lf 101715631349909) (lf 138548666662936) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120705081) (lf 135800424333344) (lf 8120705081) (lf 8120705081)) (node (lf 1135028616763703452) (lf 6936669407425293664276) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3244337)) (node (node (lf 121508719730837) (lf 125357211287616) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401632412) (lf 122057804218462) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2040037) (lf 990879885126041632) (lf 2040037) (lf 2040037)) (lf 3539301))) (node (node (node (lf 10000343173) (lf 1144021518205829148) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 6862999537914772619308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512009) (lf 5903624713299868942348) (lf 13490512009) (lf 13490512009)) (node (lf 8523849851) (lf 882808889648119868) (lf 8523849851) (lf 8523849851))) (node (node (lf 10403111059) (lf 1116999922857476160) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879528) (lf 16577036300) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 6936669404126758780942) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 120407194837147) (lf 98966650126366) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751533025091634) (lf 1466416) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122610245099679) (lf 990873288056274964) (lf 122610245099679) (lf 122610245099679)) (lf 3506491)) (node (node (lf 88521357615247) (lf 138553498501216) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325103) (lf 5460875831733246869512) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478821) (lf 108862389141536) (lf 68726792478821) (lf 68726792478821)) (lf 3309935))) (node (node (node (lf 13355786375) (lf 1026927928699289640) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 9298023799943902789678) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925315) (lf 720652909414711308) (lf 1925315) (lf 1925315)) (node (lf 70926889558109) (lf 13154385988) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 117110136316053) (lf 1135023667417153620) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 98415821029390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 990869989521391630) (lf 6376087579) (lf 6376087579)) (lf 3277077)) (node (node (lf 51129237069837) (lf 98967589650476) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 1112510067393658948) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 990873289130475540) (lf 123710025212065) (lf 123710025212065)) (lf 3227975)) (node (node (lf 8191210140627843072142) (lf 9371657643955939688476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421857) (lf 8117233999950018412552) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007267) (lf 120952453464100) (lf 2007267) (lf 2007267)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 14228676692) (lf 286731) (lf 286731)) (node (lf 123705863954585) (lf 9371720695450234617886) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940559313576148996) (lf 990866690986606600) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389566517) (lf 901156) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 1035935128356700206) (lf 1155085) (lf 1155085)) (node (lf 128655344124066) (lf 135798813229064) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 8117414146134136815628) (lf 14430150867) (lf 14430150867)) (node (lf 140204511772862) (lf 14899069022) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 7895918115861830975622) (lf 85772107743256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 1112496870435356698) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 891790798927478798) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3457315)) (node (node (lf 121506572230805) (lf 102266661453876) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138605) (lf 2023534) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 108861986488346) (lf 1892455) (lf 1892455)) (lf 3342685))) (node (node (node (lf 1089541) (lf 1144021517937393688) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 9298023796645367906344) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 990866692060708872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1040503) (lf 108858899480624) (lf 1040503) (lf 1040503))) (node (node (lf 96217938911367) (lf 900827140340645946) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 98415418376200) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330785941) (lf 5682263785514463297550) (lf 121510330785941) (lf 121510330785941)) (lf 3195139)) (node (node (lf 828750302635278484) (lf 98966515908636) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 103366105989156) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 8117261028144852451348) (lf 53332690001951) (lf 53332690001951)) (lf 3375413)) (node (node (lf 8117414157133615890572) (lf 139650862661696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362592315) (lf 12013535340) (lf 4362592315) (lf 4362592315)) (node (lf 2040009) (lf 10737811488) (lf 2040009) (lf 2040009)) (lf 3539303))) (node (node (node (lf 13221666949) (lf 954870333990141982) (lf 13221666949) (lf 13221666949)) (node (lf 3154452519) (lf 9297996777246626889772) (lf 3154452519) (lf 3154452519)) (node (lf 1646729) (lf 81373255860236) (lf 1646729) (lf 1646729)) (node (lf 17114833147) (lf 12617351228) (lf 17114833147) (lf 17114833147))) (node (node (lf 29139004497941) (lf 963880284506996808) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 98415686828044) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 693632416530776078) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260685)) (node (node (lf 981886983952629915) (lf 123155906297886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528627387) (lf 12013387824) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194654) (lf 7231970434992514236436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3375425)) (node (node (lf 105014166282383) (lf 138553766936676) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325167) (lf 6936615357632695353352) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441399517228) (lf 10738303008) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3391859))) (node (node (node (lf 1122313) (lf 1144006672784883723) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 9298185936127558189114) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449731143) (lf 720652913575460876) (lf 7449731143) (lf 7449731143)) (node (lf 68727329366109) (lf 990899678751719492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7822230220957885309074) (lf 1117010368419266646) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859493557) (lf 135799216537614) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832853147) (lf 882783596853985294) (lf 14832853147) (lf 14832853147)) (lf 3490073)) (node (node (lf 51129505521685) (lf 117659287601196) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311925) (lf 13289021510) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 87971265249306) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 35736342749213) (lf 6641611578635998052380) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305118368) (lf 666607520231620616) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2023635) (lf 891816085010481188) (lf 2023635) (lf 2023635)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16913031292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 7084333443002902364200) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026930679425286276) (lf 7231970428395444469768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980582645) (lf 120954869743652) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887652997285959254020) (lf 878307492533633076) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 891811141637423112) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 882782501369053196) (lf 14430134419) (lf 14430134419)) (node (lf 70927023841377) (lf 1048686) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 18143619751945) (lf 95667712540696) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023575) (lf 135800021843994) (lf 2023575) (lf 2023575)) (node (lf 139103053766813) (lf 9530343438) (lf 139103053766813) (lf 139103053766813)) (lf 3309861)) (node (node (lf 88521223348365) (lf 138550545711156) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472861) (lf 2023552) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 10335666202) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 878300893853155356) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 9298167911833444024360) (lf 29140078370853) (lf 29140078370853)) (node (lf 180324806475844) (lf 999873891449683976) (lf 180324806475844) (lf 180324806475844)) (node (lf 2089207) (lf 884784) (lf 2089207) (lf 2089207))) (node (node (lf 113261375897743) (lf 1135014320964337722) (lf 113261375897743) (lf 113261375897743)) (node (lf 61026049777679) (lf 98415418540040) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 7305577264003856629774) (lf 134705007206549) (lf 134705007206549)) (lf 3514795)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 2023460) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 87970862596116) (lf 69825364418591) (lf 69825364418591)) (lf 3506485)) (node (node (lf 34636831121435) (lf 123159530176596) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228341791) (lf 630578717038575624) (lf 4228341791) (lf 4228341791)) (node (lf 1117019166727536808) (lf 103364830920736) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3260781))) (node (node (node (lf 2617319431) (lf 1144021518340046878) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 9371810775139363586092) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 693631310845132812) (lf 745539) (lf 745539)) (node (lf 17114816747) (lf 108864805060676) (lf 17114816747) (lf 17114816747))) (node (node (lf 83417800140907063963435012) (lf 1117002671837872200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417811) (lf 846775145766289422) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 7231844330904412749838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 18143888236565) (lf 95668786282536) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325083) (lf 1112510066856788028) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 8117450179329202356244) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 105014032031887) (lf 139654620758136) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222010401) (lf 8190993954647226564616) (lf 35738222010401) (lf 35738222010401)) (node (lf 13503584176538450182222) (lf 999887085454999584) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3252619))) (node (node (node (lf 9740205152082650513412) (lf 878307491996762156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101166412513416) (lf 9372081006510169096264) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449731087) (lf 882782497342259212) (lf 7449731087) (lf 7449731087)) (node (lf 139105067049149) (lf 122059079008326) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 882803943187972116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569883) (lf 7231970431693979353102) (lf 14698569883) (lf 14698569883)) (lf 3244315)) (node (node (lf 33537050976269) (lf 138550008840236) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899919622172) (lf 108863664537670) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 891797393312612378) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 35736342732825) (lf 8265105201110486532124) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 84671522357256) (lf 1597507) (lf 1597507)) (node (lf 2056371) (lf 891820483057057828) (lf 2056371) (lf 2056371)) (lf 107215269134347))))) (node (node (node (node (node (lf 155653) (lf 11543085067) (lf 155653) (lf 155653)) (node (lf 10625756950164884652056) (lf 9298185919634883772444) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1614019) (lf 87970057289736) (lf 1614019) (lf 1614019)) (node (lf 2007157) (lf 107759522054180) (lf 2007157) (lf 2007157))) (node (node (lf 900812293645844612) (lf 1144021519279570988) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15772115117) (lf 806221308240166920) (lf 15772115117) (lf 15772115117)) (node (lf 13893165199) (lf 846753699786522636) (lf 13893165199) (lf 13893165199)) (node (lf 1139548161054572732) (lf 999907976175927366) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10671562903) (lf 1135032463510175844) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 9933086740) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 107761669537806) (lf 53332555767837) (lf 53332555767837)) (lf 3359007)) (node (node (lf 85837127663781805736280076) (lf 109962840309806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 14899634270) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162274341) (lf 7231970438291049119770) (lf 59930162274341) (lf 59930162274341)) (lf 3539285))) (node (node (node (lf 1204359) (lf 878307490654584856) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079196) (lf 8412526037910170271784) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56629748359175) (lf 108860778528776) (lf 56629748359175) (lf 56629748359175)) (node (lf 16980549845) (lf 12616958000) (lf 16980549845) (lf 16980549845))) (node (node (lf 94568470126724) (lf 1026927929504596020) (lf 94568470126724) (lf 94568470126724)) (node (lf 59927477723173) (lf 990866690986631176) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 9396125708) (lf 46734814781461) (lf 46734814781461)) (lf 70926889590881)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639541) (lf 10738393120) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520916) (lf 78073916407822) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3522857)) (node (node (lf 121508719763613) (lf 116561118134336) (lf 121508719763613) (lf 121508719763613)) (node (lf 7084401006900703232156) (lf 135804451029084) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892553) (lf 846764694902702112) (lf 1892553) (lf 1892553)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 1026927927893983260) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275589) (lf 6641611587432091074604) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514274869385) (lf 78074720927756) (lf 110514274869385) (lf 110514274869385)) (node (lf 1693419988264583224) (lf 120953661784112) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 882803942651101196) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 666610818766503950) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227913)) (node (node (lf 85232590831888008332066826) (lf 139648446742556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 12013535268) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 882786895388770324) (lf 140202833862871) (lf 140202833862871)) (lf 3473719)) (node (node (lf 52228882915343) (lf 139652339056726) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 630578721870413832) (lf 12953575599) (lf 12953575599)) (node (lf 8255299691) (lf 8191237162221244547104) (lf 8255299691) (lf 8255299691)) (lf 3244399))) (node (node (node (lf 9597689991) (lf 954870334661230632) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 9298276000423524368428) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794255) (lf 8117261023746805940236) (lf 1794255) (lf 1794255)) (node (lf 2072701) (lf 122058944790596) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 1026937276360065108) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 9530433550) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 846754799298052110) (lf 6241869851) (lf 6241869851)) (lf 3178773)) (node (node (lf 33537051025429) (lf 136350717116456) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026781) (lf 13154312260) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585337444088922144) (lf 9932996628) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3342661)) (node (node (lf 8191075032088930599054) (lf 9371648634557661675544) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862469153) (lf 666607514057605128) (lf 70922862469153) (lf 70922862469153)) (node (lf 111830139851395718072385586) (lf 107756703318052) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506553)))) (node (node (node (node (lf 286727) (lf 13087752250) (lf 286727) (lf 286727)) (node (lf 88521357631641) (lf 6420241643651337650206) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 999873890375467016) (lf 1613893) (lf 1613893)) (node (lf 8121131061) (lf 14764703780) (lf 8121131061) (lf 8121131061))) (node (node (lf 106507) (lf 954870335063883822) (lf 106507) (lf 106507)) (node (lf 128654538801314) (lf 1112473779482869768) (lf 128654538801314) (lf 128654538801314)) (node (lf 5839167571) (lf 76973196312588) (lf 5839167571) (lf 5839167571)) (node (lf 69827243663455) (lf 14764851292) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 98416223698964) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 882783600880680974) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3211553)) (node (node (lf 121506840682651) (lf 126455514972206) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916399599773) (lf 901171) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789637) (lf 8117450182627737239578) (lf 15369789637) (lf 15369789637)) (lf 3244381))) (node (node (node (lf 1597587) (lf 1026927927625547800) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 7084387486198430908456) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 9127690248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443416757) (lf 107759387836464) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961593105863866925062) (lf 1135014320561684532) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12617883788) (lf 999897532694511624) (lf 12617883788) (lf 12617883788)) (node (lf 12544308438262509879364) (lf 990868892426141708) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 14167680482238421270592)) (node (node (lf 101715094446217) (lf 139648178307096) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 98417029005344) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232471708) (lf 7231817312605183361044) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3260721)) (node (node (lf 121508719730829) (lf 126456722931776) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298010295745849426076) (lf 135804585246814) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876169) (lf 999887084515000352) (lf 1876169) (lf 1876169)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 878300893987373086) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 7084360466799689891884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646789) (lf 666609713886167052) (lf 1646789) (lf 1646789)) (node (lf 8389615707) (lf 108864268189756) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 1135014321366990912) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430828) (lf 990890333708189708) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104422856248672278) (lf 7231817309306648477710) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178765)) (node (node (lf 120409073901723) (lf 102265185058846) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 974896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 81372450684948) (lf 140202699579551) (lf 140202699579551)) (lf 3309885)) (node (node (lf 105014166282395) (lf 139653010145376) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 5682236760618164142088) (lf 12819325087) (lf 12819325087)) (node (lf 68726792429613) (lf 891800695740088352) (lf 68726792429613) (lf 68726792429613)) (lf 3342703))) (node (node (node (lf 10134610055) (lf 1035935127954047016) (lf 10134610055) (lf 10134610055)) (node (lf 10920724719606218145828) (lf 9298023803242437673012) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925339) (lf 7231844329804901122060) (lf 1925339) (lf 1925339)) (node (lf 70926889492573) (lf 8191345268403510935620) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 117110136348821) (lf 1144030866671910996) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 98415821045774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967087323) (lf 999877188910350350) (lf 14967087323) (lf 14967087323)) (lf 3326229)) (node (node (lf 51131384569883) (lf 105564659515436) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 107764152909892) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321377) (lf 990873290472652820) (lf 15101321377) (lf 15101321377)) (lf 3375433)) (node (node (lf 8191210140077751713934) (lf 6641584557038233780252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171361) (lf 8191020976244990836744) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007251) (lf 7248150564) (lf 2007251) (lf 2007251)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 15033983072) (lf 286739) (lf 286739)) (node (lf 123708011454623) (lf 8265006123018195828766) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 999873890375565320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564565) (lf 1048612) (lf 7852564565) (lf 7852564565))) (node (node (lf 1206980094170578948) (lf 1116999921649516590) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417261) (lf 846775145363636232) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 846753703007846412) (lf 14698586323) (lf 14698586323)) (node (lf 1148555360443547838) (lf 14899216478) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 999897533902471194) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 891790800135438350) (lf 123709890978005) (lf 123709890978005)) (lf 3195173)) (node (node (lf 103914386186381) (lf 105565196386356) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472885) (lf 1048627) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400242012121219110) (lf 120956614574106) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162463))) (node (node (node (lf 872488965) (lf 878288799225069596) (lf 872488965) (lf 872488965)) (node (lf 1859747) (lf 9371810772940340330536) (lf 1859747) (lf 1859747)) (node (lf 8486466157489704943750) (lf 990866692194926600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974951) (lf 108859033698352) (lf 974951) (lf 974951))) (node (node (lf 113811198828687) (lf 954870335869190202) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994319) (lf 135798813720584) (lf 34637904994319) (lf 34637904994319)) (node (lf 117112149942421) (lf 666610812592488462) (lf 117112149942421) (lf 117112149942421)) (lf 3227907)) (node (node (lf 828746454143238280) (lf 105563585773596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622761) (lf 107764152565796) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 693635715065659412) (lf 69825498701855) (lf 69825498701855)) (lf 3391797)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 12013535342) (lf 4362592303) (lf 4362592303)) (node (lf 2039977) (lf 990879885126139936) (lf 2039977) (lf 2039977)) (lf 3178861))) (node (node (node (lf 1105927) (lf 1008913529518686238) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 8265006130714777223212) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 8117234002149041668108) (lf 745551) (lf 745551)) (node (lf 16980599019) (lf 12617367612) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190542357) (lf 1008916280780783688) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 135799082319884) (lf 434227) (lf 434227)) (node (lf 1108007568553951382) (lf 720654008121032718) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453)) (node (node (lf 981886983818403986) (lf 138549069316126) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107355) (lf 16576790576) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161129118) (lf 103364025614356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408193)) (node (node (lf 122606352326799) (lf 139653278580836) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325151) (lf 7231763262812585050120) (lf 17114325151) (lf 17114325151)) (node (lf 13429788191944845590572) (lf 10738319392) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473779))) (node (node (node (lf 40134926082057) (lf 1144021519011135528) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 9298059838636526469184) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5302181903) (lf 720652914783420428) (lf 5302181903) (lf 5302181903)) (node (lf 68726792364093) (lf 107760730341444) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7822230218758660702340) (lf 1135024766928781398) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 806232304161914900) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070931) (lf 9529851918) (lf 14967070931) (lf 14967070931)) (lf 3522841)) (node (node (lf 33537319477261) (lf 123156845821996) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 13288529990) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778806307) (lf 8117288053041151606810) (lf 6778806307) (lf 6778806307)) (lf 3162443)) (node (node (lf 53328528793629) (lf 7084360458003596869660) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624304800) (lf 6936669400828223897608) (lf 106115624304800) (lf 106115624304800)) (node (lf 2023603) (lf 12616957988) (lf 2023603) (lf 2023603)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 6862999535715749363752) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276495052932) (lf 103363220307976) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712114405) (lf 122053039210532) (lf 16712114405) (lf 16712114405))) (node (node (lf 95118293049477) (lf 900827139937992756) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350157) (lf 9127223304) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 108861046964236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70927023841345) (lf 120954869874780) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 31338296188949) (lf 98966247473176) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361316282518) (lf 98417028399136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 9530359822) (lf 139103322218709) (lf 139103322218709)) (lf 3326245)) (node (node (lf 103914654638229) (lf 105565599039546) (lf 103914654638229) (lf 103914654638229)) (node (lf 103915996946589) (lf 120958292443228) (lf 103915996946589) (lf 103915996946589)) (node (lf 1108012517094375590) (lf 10335813658) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 55528357437477) (lf 9371972902526925963304) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477220814650114056) (lf 999873892657643528) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023655) (lf 901168) (lf 2023655) (lf 2023655))) (node (node (lf 927837191354310790) (lf 1144021520219095098) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 135798813884424) (lf 11745419407) (lf 11745419407)) (node (lf 134704470204565) (lf 81373390077966) (lf 134704470204565) (lf 134704470204565)) (lf 3547567)) (node (node (lf 32437673631771) (lf 123155772080156) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 120958292295716) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 8117288049742616723476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522869)) (node (node (lf 52229017165851) (lf 138552693194836) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 630578717843881992) (lf 8523341883) (lf 8523341883)) (node (lf 1925227) (lf 8117414157129253093408) (lf 1925227) (lf 1925227)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 878296496611885096) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 8412670155297269645356) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 693631311650439180) (lf 876611) (lf 876611)) (node (lf 17114816731) (lf 8117459212916736180292) (lf 17114816731) (lf 17114816731))) (node (node (lf 83418980732527781374738436) (lf 1135017070347386952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 882803942785318926) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 7305631307199385174030) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 18143888236557) (lf 98967321215016) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845856923) (lf 103366106398780) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329693) (lf 108861583835156) (lf 70925010329693) (lf 70925010329693)) (lf 3195205)) (node (node (lf 122606218076303) (lf 139654889193596) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221944865) (lf 639585921125171208) (lf 35738221944865) (lf 35738221944865)) (node (lf 13503584176538450182190) (lf 999887085589217312) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3408249))) (node (node (node (lf 9740205152083657170950) (lf 1008913530458210348) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745468579) (lf 9150612004428334268512) (lf 11745468579) (lf 11745468579)) (node (lf 1695943) (lf 9395535884) (lf 1695943) (lf 1695943)) (node (lf 139104664395965) (lf 13288439878) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2080579607) (lf 1135030264486920288) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574676) (lf 1112496870032703508) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16846119067) (lf 7305757407988951777294) (lf 16846119067) (lf 16846119067)) (lf 3277083)) (node (node (lf 51129237020685) (lf 139649520484396) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 14764703795) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930162520133) (lf 10335059994) (lf 59930162520133) (lf 59930162520133)) (lf 3342667)) (node (node (lf 53328528777241) (lf 9371909845535072895004) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 8117261021547782684680) (lf 565315) (lf 565315)) (node (lf 1859795) (lf 13153894436) (lf 1859795) (lf 1859795)) (lf 13087473688))))) (node (node (node (node (node (lf 286725) (lf 13087637548) (lf 286725) (lf 286725)) (node (lf 10625756967207516225564) (lf 9298275991627431346204) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630403) (lf 720650715760164872) (lf 1630403) (lf 1630403)) (node (lf 8389599349) (lf 13288128548) (lf 8389599349) (lf 8389599349))) (node (node (lf 7379454317793297612932) (lf 878300895061114926) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772016803) (lf 1112466082901360648) (lf 15772016803) (lf 15772016803)) (node (lf 14966972559) (lf 9395634188) (lf 14966972559) (lf 14966972559)) (node (lf 139104597278908) (lf 108860241969222) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10268893319) (lf 1144039662764933220) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 990890334245060628) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 8117450176030667472910) (lf 68725987057693) (lf 68725987057693)) (lf 3490079)) (node (node (lf 88521223397525) (lf 117659421818926) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399665325) (lf 1466476) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328208785445) (lf 103364428267546) (lf 64328208785445) (lf 64328208785445)) (lf 3408215))) (node (node (node (lf 1335431) (lf 900827138058944536) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 9150395800859894513704) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768226848834) (lf 8191246156226359771144) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980549813) (lf 103361341259824) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 1035935128759353396) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 990890333439754248) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 9396142092) (lf 64327672045637) (lf 64327672045637)) (lf 70926889590849)) (node (node (lf 88520954929289) (lf 123155503644696) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543145) (lf 990890335050367008) (lf 4362543145) (lf 4362543145)) (node (lf 1008927827197329564) (lf 5903651739295679725588) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178801)) (node (node (lf 103914386137229) (lf 117660629778496) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401697964) (lf 122057804054622) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1892521) (lf 882793492458536992) (lf 1892521) (lf 1892521)) (lf 3342691))) (node (node (node (lf 4630814725) (lf 1116999920441557020) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 7895990184446622285868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646791) (lf 8117206980551277395980) (lf 1646791) (lf 1646791)) (node (lf 1693423836756623416) (lf 107764756545596) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10403094675) (lf 1026927930309902400) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 1112496869495832588) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 693632410356760590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 85232590957988797898440714) (lf 94568603549726) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9150449853405299277976) (lf 107764152565808) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 891794094777729044) (lf 123710025162911) (lf 123710025162911)) (lf 3359035)) (node (node (lf 86441664369572614550798358) (lf 126458870415456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 630578722004631560) (lf 12953575583) (lf 12953575583)) (node (lf 1925347) (lf 882793495277371424) (lf 1925347) (lf 1925347)) (lf 3260783))) (node (node (node (lf 10134560903) (lf 963877533915988008) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 9372062976718496792620) (lf 31339370061861) (lf 31339370061861)) (node (lf 1925327) (lf 693631315676971020) (lf 1925327) (lf 1925327)) (node (lf 70926889607277) (lf 13154222148) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 99516339658901) (lf 1035944475614822484) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661720085) (lf 990890333842407438) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087635) (lf 882783596853886990) (lf 6376087635) (lf 6376087635)) (lf 3195157)) (node (node (lf 51129237069845) (lf 138549740404776) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311931) (lf 16577495108) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337444088905760) (lf 9933013012) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3162439)) (node (node (lf 8191210140627843104918) (lf 7895918118056491204636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96716463925156082222497824) (lf 6936642379230459625480) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2023669) (lf 108856349163556) (lf 2023669) (lf 2023669)) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 13087801408) (lf 548871) (lf 548871)) (node (lf 106113677910173) (lf 7895981169550786134046) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 74774172958728) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389566565) (lf 14898937892) (lf 8389566565) (lf 8389566565))) (node (node (lf 122891) (lf 1008913530592428078) (lf 122891) (lf 122891)) (node (lf 128655344124076) (lf 806232303356608520) (lf 128655344124076) (lf 128655344124076)) (node (lf 6107603027) (lf 7231970430594467725324) (lf 6107603027) (lf 6107603027)) (node (lf 115457138711704186634616894) (lf 14764998748) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671546503) (lf 1144050657881211000) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 806232304564568090) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 108861181181966) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3277089)) (node (node (lf 86322065875085) (lf 136351119769646) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 1466478) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 8191237158922709663770) (lf 16443547845) (lf 16443547845)) (lf 3277149))) (node (node (node (lf 1597603) (lf 1116999920173121560) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 9297996775047603634216) (lf 6644080675) (lf 6644080675)) (node (lf 8486466157489772093634) (lf 9127706632) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298276040562678857908) (lf 107759522054192) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9961593105864873598986) (lf 1144021519816441908) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 999873892053663752) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 999876090338721804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 14167680482238152835136)) (node (node (lf 101715631349897) (lf 92369446043676) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639529) (lf 135800424497184) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 8117288054694580748428) (lf 136352327729216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9298023808193998979228) (lf 12013387884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876137) (lf 87969520451616) (lf 1876137) (lf 1876137)) (lf 3408231))) (node (node (node (lf 10000375941) (lf 878307491057238046) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608580) (lf 9297969755648862617644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490495625) (lf 6936642381429482881036) (lf 13490495625) (lf 13490495625)) (node (lf 8389615675) (lf 120958896275516) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 1144021520621748288) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430824) (lf 1112510063635562508) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976631495) (lf 84671925010446) (lf 122609976631495) (lf 122609976631495)) (lf 3195149)) (node (node (lf 837756402579759250) (lf 105563719991326) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104750433446281242) (lf 2023472) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9371954918371161194702) (lf 9932505108) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326269)) (node (node (lf 122606352326811) (lf 126459138850916) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325179) (lf 639585916293333000) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441399517284) (lf 120957017227296) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1116999921246863400) (lf 11208351879) (lf 11208351879)) (node (lf 10920688686960707141640) (lf 9298185932829023305780) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 128657491869890) (lf 87970325725196) (lf 128657491869890) (lf 128657491869890)) (node (lf 70926889492541) (lf 990899677409542212) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6641530511650192507012) (lf 1008923977362178134) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568007182266614972436) (lf 98415821193230) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 78072573624334) (lf 14832853203) (lf 14832853203)) (lf 3375385)) (node (node (lf 18143888187405) (lf 109962706092076) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 107764153057348) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 81372451274772) (lf 15101304993) (lf 15101304993)) (lf 3408201)) (node (node (lf 1318945) (lf 6862945485923151052828) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 666607518889443336) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007219) (lf 7382368292) (lf 2007219) (lf 2007219)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 15302418532) (lf 548883) (lf 548883)) (node (lf 106113677893785) (lf 6641602578033813061672) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276696404162) (lf 74774038839304) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564533) (lf 120953527566372) (lf 7852564533) (lf 7852564533))) (node (node (lf 1206988890263601156) (lf 1135014320159031342) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538393350181) (lf 1112492471180820488) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 107761535320076) (lf 14295916691) (lf 14295916691)) (node (lf 140204243140798) (lf 901228) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 13745439023113) (lf 92369177608216) (lf 13745439023113) (lf 13745439023113)) (node (lf 2023615) (lf 98416626335770) (lf 2023615) (lf 2023615)) (node (lf 139103322218715) (lf 120955809267726) (lf 139103322218715) (lf 139103322218715)) (lf 3227941)) (node (node (lf 121506572230797) (lf 116560312827956) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557073053) (lf 1466496) (lf 106115557073053) (lf 106115557073053)) (node (lf 13208400238163494748198) (lf 122056126218266) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3211615))) (node (node (node (lf 1409359877) (lf 878296495806578716) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902627) (lf 8412679160297501147176) (lf 29139809902627) (lf 29139809902627)) (node (lf 1646665) (lf 990866693402886152) (lf 1646665) (lf 1646665)) (node (lf 974935) (lf 14764703792) (lf 974935) (lf 974935))) (node (node (lf 113260302033030) (lf 1008913531397734458) (lf 113260302033030) (lf 113260302033030)) (node (lf 61027123601455) (lf 98415418392584) (lf 61027123601455) (lf 61027123601455)) (node (lf 134705007206597) (lf 666610813397794830) (lf 134705007206597) (lf 134705007206597)) (lf 3252619)) (node (node (lf 828750302635278472) (lf 109961632350236) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 108863664209956) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938719) (lf 720657306655916052) (lf 52232909938719) (lf 52232909938719)) (lf 3424565)) (node (node (lf 18144022454295) (lf 138551887888456) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592287) (lf 5460866824533992112136) (lf 4362592287) (lf 4362592287)) (node (lf 1646761) (lf 999887084515098656) (lf 1646761) (lf 1646761)) (lf 3195245))) (node (node (node (lf 1006706695) (lf 1116999920575774750) (lf 1006706695) (lf 1006706695)) (node (lf 6912598055) (lf 9150449846254446313516) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 666609719254876172) (lf 876623) (lf 876623)) (node (lf 16980599003) (lf 12617515068) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801155093) (lf 1026930679290298440) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 720654013691068430) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 720654008926339086) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326221)) (node (node (lf 981886983952621714) (lf 139648580960286) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845873339) (lf 882808893070671932) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918370892693662) (lf 8117414150532183326740) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3440961)) (node (node (lf 122608365609119) (lf 138553901154406) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 78074452492296) (lf 1581121) (lf 1581121)) (node (lf 1639378441399468076) (lf 10738466848) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3506547))) (node (node (node (lf 9740061028098481635332) (lf 878297596391964716) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 9298185939426093072448) (lf 11342766217) (lf 11342766217)) (node (lf 7449862223) (lf 76969035464716) (lf 7449862223) (lf 7449862223)) (node (lf 114852675792889672658288700) (lf 107760730357828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7822230220957683957892) (lf 1026943873429831776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846777897163571348) (lf 98416223092756) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16846151899) (lf 78072573722638) (lf 16846151899) (lf 16846151899)) (lf 3162395)) (node (node (lf 51129505521677) (lf 125355869110316) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 16577511494) (lf 68723839311901) (lf 68723839311901)) (node (lf 106993846205060452603936802) (lf 846761396367818778) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3195211)) (node (node (lf 35736342749209) (lf 7084387479601361141788) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624272032) (lf 7231817306008113594376) (lf 106115624272032) (lf 106115624272032)) (node (lf 2056419) (lf 990895278289027108) (lf 2056419) (lf 2056419)) (lf 3277185)))) (node (node (node (node (lf 1204357) (lf 878287699444989976) (lf 1204357) (lf 1204357)) (node (lf 864779649745649816) (lf 7084360464600666636328) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630279) (lf 8117414143935113560072) (lf 1630279) (lf 1630279)) (node (lf 16712114389) (lf 122053173428260) (lf 16712114389) (lf 16712114389))) (node (node (lf 10470137988) (lf 954870335466537012) (lf 10470137988) (lf 10470137988)) (node (lf 59927477755949) (lf 12013600776) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 891789700623810572) (lf 1744981) (lf 1744981)) (node (lf 70927023808609) (lf 120954869891164) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 31338296188937) (lf 102264782405656) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543157) (lf 846775146974248992) (lf 4362543157) (lf 4362543157)) (node (lf 123709890928797) (lf 9530507278) (lf 123709890928797) (lf 123709890928797)) (lf 3375401)) (node (node (lf 121506840682645) (lf 125356808634426) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100905971885) (lf 120954869743667) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892581) (lf 990876589007536154) (lf 1892581) (lf 1892581)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 954870333855924252) (lf 2483134469) (lf 2483134469)) (node (lf 29139809902597) (lf 9298275998224501112872) (lf 29139809902597) (lf 29139809902597)) (node (lf 180324806475784) (lf 74774173548552) (lf 180324806475784) (lf 180324806475784)) (node (lf 2023639) (lf 1048624) (lf 2023639) (lf 2023639))) (node (node (lf 1543675923) (lf 900827140743299136) (lf 1543675923) (lf 1543675923)) (node (lf 12819226767) (lf 806222408020246540) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364932) (lf 8191020979543525720078) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3383707)) (node (node (lf 32437673615379) (lf 126454307012636) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711688377) (lf 135804450734116) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 720657311621971988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359031)) (node (node (lf 18144022421519) (lf 139652204838996) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 6936606350433440595976) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 846764698258341920) (lf 7449976939) (lf 7449976939)) (lf 3342701))) (node (node (node (lf 1543626759) (lf 878300894658461736) (lf 1543626759) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 8265105209906579554348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 6936669403027247153164) (lf 876635) (lf 876635)) (node (lf 17114816699) (lf 891820485607211076) (lf 17114816699) (lf 17114816699))) (node (node (lf 83418980840616371656237074) (lf 1144024269602144328) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1532083) (lf 891811142040076302) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 87970459942926) (lf 6376104027) (lf 6376104027)) (lf 3260687)) (node (node (lf 33537319477275) (lf 105564391079976) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227824150620029082) (lf 891820490371940420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 8117459186528457113620) (lf 53332690051105) (lf 53332690051105)) (lf 3227973)) (node (node (lf 122608365592731) (lf 6420169582758764707864) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862567473) (lf 639585921259388936) (lf 70922862567473) (lf 70922862567473)) (node (lf 13503516619794991923246) (lf 87969521041440) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424633))) (node (node (node (lf 9740205152083657170948) (lf 1026927928967725100) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12550791341) (lf 9298276031209849946212) (lf 12550791341) (lf 12550791341)) (node (lf 1827023) (lf 990868890009763852) (lf 1827023) (lf 1827023)) (node (lf 139105000128732) (lf 13288456262) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5838675991) (lf 1144037463741677664) (lf 5838675991) (lf 5838675991)) (node (lf 466983) (lf 891811142442729492) (lf 466983) (lf 466983)) (node (lf 9224371956933029675162) (lf 103363622961166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293467)) (node (node (lf 51131384569877) (lf 98967723868206) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 14765416540) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520101) (lf 84669643391002) (lf 59930162520101) (lf 59930162520101)) (lf 3342675)) (node (node (lf 53330676293661) (lf 9150593952646429409308) (lf 53330676293661) (lf 53330676293661)) (node (lf 581699) (lf 693629116787933192) (lf 581699) (lf 581699)) (node (lf 1859763) (lf 990899676335603748) (lf 1859763) (lf 1859763)) (lf 13087506460))))) (node (node (node (node (node (lf 548869) (lf 11677491246) (lf 548869) (lf 548869)) (node (lf 10625756967207516225560) (lf 9372062967922403770396) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1728707) (lf 882780298319003656) (lf 1728707) (lf 1728707)) (node (lf 8121131109) (lf 999907975236206628) (lf 8121131109) (lf 8121131109))) (node (node (lf 900812294652502150) (lf 878307492130979886) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15772115119) (lf 806222407751811080) (lf 15772115119) (lf 15772115119)) (node (lf 1843401) (lf 990868890009862156) (lf 1843401) (lf 1843401)) (node (lf 2089087) (lf 122060555403356) (lf 2089087) (lf 2089087))) (node (node (lf 14429659287) (lf 1117019164512288870) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 98416223682580) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 8191237152325639897102) (lf 68725718556701) (lf 68725718556701)) (lf 3522847)) (node (node (lf 88521223397517) (lf 123156980039726) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399665309) (lf 974956) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604257418382426148) (lf 8117414153830718210074) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178845))) (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 1008911880453062808) (lf 9297969753449839362088) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98530627489893313900199942) (lf 120955406614536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547861) (lf 13153894448) (lf 16443547861) (lf 16443547861))) (node (node (lf 9961448981879698046982) (lf 1116999922052169780) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59927477723149) (lf 990866692798906376) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 9396289548) (lf 51132995510293) (lf 51132995510293)) (lf 70926889394241)) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543129) (lf 98417028988960) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520860) (lf 693635709696950292) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3211569)) (node (node (lf 121506572181645) (lf 123158187999296) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697948) (lf 122057804071006) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16711999657) (lf 10737713184) (lf 16711999657) (lf 16711999657)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 1135014318951071772) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 8264925065921484406828) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512009) (lf 5682263784414951669772) (lf 13490512009) (lf 13490512009)) (node (lf 136905708437688) (lf 8117450201319434911804) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161191059) (lf 1035935129564659776) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681343016) (lf 12013633548) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653250196) (lf 693632411162066958) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293449)) (node (node (lf 102815008792731) (lf 95668115193886) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 417840) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 9932406804) (lf 140202833862815) (lf 140202833862815)) (lf 3440955)) (node (node (lf 86441664369572614550765582) (lf 136354475212896) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114341567) (lf 630578723212591112) (lf 17114341567) (lf 17114341567)) (node (lf 2056427) (lf 882793496485330976) (lf 2056427) (lf 2056427)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 1008913530189774888) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 9372080991117006307372) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794243) (lf 720652908609404940) (lf 1794243) (lf 1794243)) (node (lf 68727732019293) (lf 13154238532) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 117108525703317) (lf 1117009268907638868) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 999877190588547086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8255168603) (lf 9529753614) (lf 8255168603) (lf 8255168603)) (lf 3227925)) (node (node (lf 33537051025421) (lf 139649252048936) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 990899682174271556) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 9933160468) (lf 15101321437) (lf 15101321437)) (lf 3211591)) (node (node (lf 8191210140627843104910) (lf 8264852999531353325596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268288241696) (lf 81372987424776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2056437) (lf 393252) (lf 2056437) (lf 2056437)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 13423370312) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 8264916051025648255006) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953868501719538221060) (lf 9127198728) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8389566549) (lf 884772) (lf 8389566549) (lf 8389566549))) (node (node (lf 221195) (lf 1026927929101942830) (lf 221195) (lf 221195)) (node (lf 128655344107682) (lf 98415417786376) (lf 128655344107682) (lf 128655344107682)) (node (lf 102157552558725185994768402) (lf 103363488743436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140204511772894) (lf 14899052638) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14429708439) (lf 1144052856904466556) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 98416625745946) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 891790798793261070) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3293473)) (node (node (lf 103914386186389) (lf 139649654702126) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 974958) (lf 139100906021021) (lf 139100906021021)) (node (lf 134155788370116) (lf 882790197950447642) (lf 134155788370116) (lf 134155788370116)) (lf 3293533))) (node (node (node (lf 873787397950718084) (lf 1135014318682636312) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10699552943005363372067) (lf 8486367057400671240232) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 7896134315035445444742) (lf 9127854088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 991351) (lf 13288128560) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044522893318) (lf 878307492936286266) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 1112511162878771208) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785989) (lf 76974404763660) (lf 121510330785989) (lf 121510330785989)) (lf 3162371)) (node (node (lf 720660063086346376) (lf 94568469331996) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639513) (lf 12012879908) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 84672327663636) (lf 69825498701911) (lf 69825498701911)) (lf 3326257)) (node (node (lf 8117414157133615939732) (lf 138551351017536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 16576790636) (lf 1564735) (lf 1564735)) (node (lf 16711983305) (lf 891800691847594016) (lf 16711983305) (lf 16711983305)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 900827138461597726) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 7084387488397454164012) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 7231790286609372577804) (lf 13490495625) (lf 13490495625)) (node (lf 8523833403) (lf 122058407919676) (lf 8523833403) (lf 8523833403))) (node (node (lf 46730922074131) (lf 954873085252239432) (lf 46730922074131) (lf 46730922074131)) (node (lf 1369129474381414440) (lf 98415686811660) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122609976533143) (lf 8191048001141289992206) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 981871590655615122) (lf 117658348077086) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105016045559963) (lf 12013371440) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 990873288056373268) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3350935)) (node (node (lf 88521357582479) (lf 136354743648356) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 639585917098639368) (lf 12819226783) (lf 12819226783)) (node (lf 1639370194860933164) (lf 122056528871456) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359091))) (node (node (node (lf 13355835527) (lf 1135014319756378152) (lf 13355835527) (lf 13355835527)) (node (lf 10920724715757726105608) (lf 9298023806540972556346) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6375989319) (lf 8117288045344570212364) (lf 6375989319) (lf 6375989319)) (node (lf 70926889361469) (lf 990899677543759940) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7822122132367603810436) (lf 1026938375871692886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 78073916481550) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846135515) (lf 78073915801614) (lf 16846135515) (lf 16846135515)) (lf 3408153)) (node (node (lf 33537319477269) (lf 116559775957036) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 13288128563) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095008) (lf 81372451291156) (lf 123709958095008) (lf 123709958095008)) (lf 3424585)) (node (node (lf 18144022470681) (lf 7084306414808068325404) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624304824) (lf 666607519023661064) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056439) (lf 882808885621522468) (lf 2056439) (lf 2056439)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 16644595832) (lf 548899) (lf 548899)) (node (lf 123705863938201) (lf 8412490009113151242280) (lf 123705863938201) (lf 123705863938201)) (node (lf 954873085387358340) (lf 74774173057032) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852433461) (lf 120953661784100) (lf 7852433461) (lf 7852433461))) (node (node (lf 1206988891270258698) (lf 878304193998700596) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941055082509) (lf 882803942382665736) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 8117450174931155845132) (lf 14698602707) (lf 14698602707)) (node (lf 70927023841401) (lf 1048684) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1368215) (lf 98416626499610) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 122055320911886) (lf 139103053766869) (lf 139103053766869)) (lf 3260709)) (node (node (lf 121508719730843) (lf 125356405981236) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 1048695) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007367) (lf 10335649818) (lf 15504007367) (lf 15504007367)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 878297595318222876) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 8412724196293774934056) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 999873891315466248) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040055) (lf 14898937904) (lf 2040055) (lf 2040055))) (node (node (lf 113261375774854) (lf 1116999922454822970) (lf 113261375774854) (lf 113261375774854)) (node (lf 61026184060943) (lf 135798813736968) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330671253) (lf 7231790287708884205582) (lf 121510330671253) (lf 121510330671253)) (lf 3326211)) (node (node (lf 828750302635262088) (lf 116558702215196) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 974884) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 7231844334202947633172) (lf 69825364451359) (lf 69825364451359)) (lf 3473717)) (node (node (lf 18144022454287) (lf 139651399532616) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523358271) (lf 5682227753418909384712) (lf 8523358271) (lf 8523358271)) (node (lf 16711753897) (lf 87968312590368) (lf 16711753897) (lf 16711753897)) (lf 3244397))) (node (node (node (lf 1543577607) (lf 1135014319085289502) (lf 1543577607) (lf 1543577607)) (node (lf 11745435815) (lf 9298023798844391161900) (lf 11745435815) (lf 11745435815)) (node (lf 647179) (lf 5903651734897633214476) (lf 647179) (lf 647179)) (node (lf 16980598971) (lf 990895279497248828) (lf 16980598971) (lf 16980598971))) (node (node (lf 46732801187861) (lf 1035937878545055816) (lf 46732801187861) (lf 46732801187861)) (node (lf 417827) (lf 98415820439566) (lf 417827) (lf 417827)) (node (lf 1108007568553853078) (lf 6936696425724523053070) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162383)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 990895284127760444) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 107762072190996) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3547567)) (node (node (lf 87421577519247) (lf 138555109113976) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356162593) (lf 8117206978352254140424) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438291503) (lf 990879886334459936) (lf 69826438291503) (lf 69826438291503)) (lf 3539315))) (node (node (node (lf 9740205143286557491204) (lf 878300894926897196) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416524425) (lf 9298276015816687157320) (lf 12416524425) (lf 12416524425)) (node (lf 6375989263) (lf 846753699786424332) (lf 6375989263) (lf 6375989263)) (node (lf 114852565098911132447113276) (lf 120959567364166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822230220957885309060) (lf 1035951072684589152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098981675520925874) (lf 846775146168942612) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070875) (lf 78072707940366) (lf 14967070875) (lf 14967070875)) (lf 3195163)) (node (node (lf 51131384602653) (lf 136350985551916) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810909) (lf 108863664521286) (lf 68723570810909) (lf 68723570810909)) (node (lf 8634112179769926238370) (lf 882790193923653658) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260747)) (node (node (lf 53328528793625) (lf 9298023790048298139676) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115490054304) (lf 7305604282303086018568) (lf 106115490054304) (lf 106115490054304)) (node (lf 2056403) (lf 103361341259812) (lf 2056403) (lf 2056403)) (lf 3309953)))) (node (node (node (node (lf 1335429) (lf 878297595049787416) (lf 1335429) (lf 1335429)) (node (lf 1008894837821505688) (lf 7896017203845363302440) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 56630151028807) (lf 846751504118808584) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712114357) (lf 8590819364) (lf 16712114357) (lf 16712114357))) (node (node (lf 11543879812) (lf 963877534721294388) (lf 11543879812) (lf 11543879812)) (node (lf 59926672416781) (lf 9127780360) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 120955675049996) (lf 51132995625029) (lf 51132995625029)) (lf 70927023808577)) (node (node (lf 10330428900450345598996) (lf 105563317338136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 882803943993278496) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 990869991937769486) (lf 139103322218653) (lf 139103322218653)) (lf 3424553)) (node (node (lf 103914654638221) (lf 138550948364346) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971869) (lf 120958292590684) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023721) (lf 999883786920116250) (lf 15504023721) (lf 15504023721)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 9372062974519473537064) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 74775381508104) (lf 13490512069) (lf 13490512069)) (node (lf 1693423836756623476) (lf 999920069864292400) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1812111379) (lf 954870336271843392) (lf 1812111379) (lf 1812111379)) (node (lf 104465350049934) (lf 98415686221836) (lf 104465350049934) (lf 104465350049934)) (node (lf 990909030104334484) (lf 666610817424326670) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178761)) (node (node (lf 50031738740763) (lf 136349911810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 12013371428) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 720657312829931540) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408183)) (node (node (lf 34636831121423) (lf 123159664394326) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341855) (lf 76974940848136) (lf 8523341855) (lf 8523341855)) (node (lf 7315742819) (lf 107762877497376) (lf 7315742819) (lf 7315742819)) (lf 3162479))) (node (node (node (lf 2617368583) (lf 878307491728326696) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 9371909854331165917228) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063621130) (lf 7231817308207136849932) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16846119099) (lf 891820485741428804) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371454885892) (lf 963886881576763476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466531) (lf 9529876494) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 720654012952870926) (lf 6241869907) (lf 6241869907)) (lf 3293455)) (node (node (lf 51129505521691) (lf 117659019165736) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 13153894451) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 120956211920916) (lf 70925010329633) (lf 70925010329633)) (lf 3260741)) (node (node (lf 122606218043535) (lf 6641530511643681980440) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567457) (lf 639585922467348488) (lf 70922862567457) (lf 70922862567457)) (node (lf 13503584176538449985582) (lf 87969521057824) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3449251))) (node (node (node (lf 756688309476966532) (lf 1116999921515298860) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772016813) (lf 9372063007504822370404) (lf 15772016813) (lf 15772016813)) (node (lf 1695887) (lf 76973061996556) (lf 1695887) (lf 1695887)) (node (lf 139105000128700) (lf 13288603718) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 5838659603) (lf 1035953271707844708) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123072213014) (lf 9932529684) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 8117414147233648443406) (lf 1810525) (lf 1810525)) (lf 3326235)) (node (node (lf 51131384569869) (lf 102266258800686) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 14764925020) (lf 106115557187765) (lf 106115557187765)) (node (lf 55531981545509) (lf 882790193923751962) (lf 55531981545509) (lf 55531981545509)) (lf 3375445)) (node (node (lf 53330676293657) (lf 9298167905236374257692) (lf 53330676293657) (lf 53330676293657)) (node (lf 680003) (lf 693629117995892744) (lf 680003) (lf 680003)) (node (lf 1728691) (lf 999906875724562468) (lf 1728691) (lf 1728691)) (lf 13087522846))))))
set_option maxRecDepth 524288 in
private def p26346 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e2ef853d0f8a1f1c3cb4f2b8116058405f8f2b01310a06014828102a53fee3ad86c09fbf13bc7ef4ff988c614923e4c7990f913fde2c5858d0c011d9e34485de8157018404683fd0d821b643b3807700f202a4055842701fa0ef41288ebe9feb00fc15285830d693fce2de85de9d7f3dac03b832b1d7d3fc62088fef9dce173a7f6c1a11fd7011c04e46c98e9e1b22044c18b0d09021e043801b01113fa6339850c9fcf016c7b54fe587da0cc419d80ec9fc7124c27e4fe183ae0c6a7efc4ed0c013f767ae85d29f2f09dc18d46f78fce1bda694c5c51f2d1e266948788882f100c20b4fd189ee076c7e84fdb8d821b363f386cc96af2d5c5ac831a9fb30f8c7bb4fd787c619ac4d74fd587c63952724ce470cd63922752c2dd1d491e363c687c70ebd3f4e27585249fa3053c520c023016928f633985d0947328f451c869d14813f3e15e831a9f9b18f403584d69f63149c29286570c463ec21aec2dd07960d727e5c66f1d113f2633989ae9f8f26c44d3869d13593f162b0850c9f870b741ae4fc18cda19cc68f44d58c7a13527dfc70d04013ef61ed82ca9f77171c3004fb9850611b2397c74f0e5d3ede24886008fa31f442f14fb5809a063406280f49f6702ec01181548e0b1e843824fb189623ebe7d586009f5b040c7a74f77890e2682372c1db1eed01f63f386e480f701f4000807a8edf1f7c3b74f838a9a18f408784d48dcf1f6437346f58dea1f943ac4f6f9ede153c05a84911f053eae20485c508d93ea62e385c50c013e9e08c845704021bd43f287089e8313ac7a04f298c7a3ca27d2c3db04093e8e0e68f749f43046401a8f9f817e03627cec56d09113e6e015846c9f3313dc0a84f9784660a427cac4090c0128b60c3809c944f28b41b08a269f27156c2864f2f85c6093222bc45708a63cba7c8c12701013e3e00e81529f1b100c2268f529f1713dc0aa4f8980c63aaa36ac74f0da93e1e08980768e1b1f1c3864f858fce1e227c1c06b09a93e067b98f7f803602d27bec6230cfd3dee06286849ef3018c05a4f77818a3dd627b814e9ee7068404e4f71806602527b7c63d0c72155a7b6c63d0c7215327b5c03300f13da61a981509ecf056c7a880bf1e551bee3e386fa9ecb0d543304f63853e3d867ac80949ebf19cc153817f0ba23abc04b4f5d8aaa1e3a7adc2e105be00ba7acceaf0ba13d5e13382448e5b1e643964f27807e3c9a7aac277025602127a9c051096e105a7a8c08b007605b40494f4f8106020419f81309e9b073c0e8831a9e9700ec04c87bb9d5e173a2aac7990f7515462aa84630aa13d26232846b0a9d3d1e08584d29e0f18e41e68f068d2718e43494f45871a195c33f4f4380ee1b5e36b87e50d7d07ae183830303d53d062b485268ef71dec22f46c38fb21b0a79fc6d90f6b1f9c3da4ec78c6e3b1a79ec3431d8d3cee1e383f486970b5409d834a9e730b541a54f378ea21fc63f987f09e6b13a40e181429e670c4c1fa4f3184320fca797c0bf02853cb679280948eb71f9c3ad4f2b82863acc3654f279e4e024a794c49109a93c9e2078f258daa1d3c3b147358fbe1cd2791c0d505d51d163f987449e4305a46954f1f83ce0baa78ec6390a861a4c18984d88ddf1bbc1754f1b8c4219f2786c62f06463c3275fc26b05fe3afc38e4f198c4a0be239dc17d18c51aee35d873a85d70b4c1754f178c72194434747818fd61e02788c32d0c5e3c42390c7cd0e413c563aa87dd8fbe1f7217dc2db05f53c4e328867e9e2309c432187e18e421f343f04f0f865a18bc169860b04723c3632182e903cf1ccc3ed41e383c60c4c0f34c5782ca315a785c2031e131b34694c7e70e151f3e69481691aa91ebe3e687ae8ddf1bbc08f46ed8dda047a35ec6bd0f9e178a377c6ef0e671fac3994f078cba1a4a39ec6bd0e7a0bfa38fc7df0e3d1eae3f987aa9e0b047c17f8ebf0dd934960ba8d248de305a40ad8d3a8d731ae43784e2b85ba18e432e860085ef0b6c17b42f985b60be2714ce2b0cd638a2781c64d06930b541a44f018ca21a4277fc19d044d3bf606d875f0dd31f1c3744efb8922130a342c4f1029d0bd616d82f48d031a142f3868093df27bc50e836714553be631e81070922134a1fbc6230d0504de2f385f7098104be09b8307025d0fce1fb830307e53bde0ce84b70a493bd60e68ef3818a053a778c1a11ddf013c04e4eed826a04cc0ccc1991dd13bae0738ee9809a0272773c7b70ebb1f643ae431186220fba772c04d034e0272771c04f083110c62028430898f013c04f44bf897e17ac2634ee18bce17dc25e4edf81d2130a76ec03d052e025476dc2c91db31b343f387268d6b025436786b50eba104276bc50d1dab1b44769c7c70f193b461fd8583008a1042767c7610e331e6438c434f869e072c0a64ecd856e3b12756c03d1d5a0252765c6730ba5025604580949d930114133843700b601e2763c6190c8d3b1604680aa9d870cec1fa47658fca1d92760c2ff0e623afe3f9873c9d7b10dc73f4ebb8232080a75cc06101553a9e1e986511d4d3ade3658eb58fca1b5a092c12506353ace3f286f49d631bdc3f386d89d5f1eec3cc86d29d5b092436787158fb21c52755c47f016d3aa623284888f3f1e843cf4ea78c72151c3494ea5879a19741ae4ea38c72096e12d859a9d43041c2694e9f8ae2164a31fc62f0c7d) (q (ReplayFast.packedGroup 6 0x2d287cc1b701511c6e38d87bc8f03016c0198780a1ef12142a750f589c61d0a81cc0bf207143ce01d8094a1e307c416550ef859202b4876ceb50e4916662cc831aa1d73ad486c50e98f6e1ef436187150e5e0924167800b03f201d2873c6e10ef5439631482f6a1c7002c03c4ec9886e00e476450e1853216f486e90b2a02b3b3c12441df83be02d2764cec90b06405286fc00900e942f627a90bca1bb15543a050db808a160c20950d980c211cc05450d78a76132421750d5856e02b2766c4791d99434e0ca809ca1a319ac2b08510a19f0c8c32050c58086016c21b90c4a19b149c29286230ca61802865c0bf1fc1432632e90c7879a1a423bac79f0ee943168428ffb20890f2e1e58152a08b010c82250c3853242ba84cc1c10aba4262860ced308bd42fe81b908d0dc21e4285ec5c708d942ee0db8479015a177485cc7c90dbd42de02a90909f5b3eb404050b5836e3d2a859c583215d42c636a809889af043c26b50af8b7a173a7cbc2751f2d42b636a8f50a15711d439f50a9a0d602627e7c2bb1f9d126624c84d4a06f157481b50a78012036a852c191214703140a950a189d6148a84fc6c10d9a3dba24dc4cd0935427639882e8a0a70c0c0f24fe1837613a40a1478182da414c84241d983b23f82256c48b099612b43c08784a04f138c0db90270285426e39e871d04e1426684690978406425638686dca11b11dc8465093825e2442848c1b708af115c054508f817e036a846c1c10151422e0308473036e056c844c0a91d6e024a843c05500ed421608c8076a107156c28450819e4a3f4283fc6e90da141f637386f8a0f70a5c04a50798b760a4283bc2330aed416630f9058a0eb070c3e65073a0d23ae2838c477038602b2837c0ed0c5603ba836c33305ed41ae7928410a0d31b643668094a0cf03b4077862b05ed419631482faa0c702fc0b087a09e5f12742068f2f01e103de07b8244a0c31d0c3ca505f880611b282ec4fb06b6054a82dd00d0dae01d2826c4772099416619b864681ef0b8c078c0f7003a03c282bc29704ce3dc47ed8f6a89f313e4300505583924022812c1612049414e7ed8092a0a30a5c7648fdb1ee1413e0bd84a70fad41360e180a8a097129c06d50499d6e3ae2823c6cd01314116253840ea0871b2c04c47af8f5e0bfa820c2ad059140fe05a806b063540f624884d2a01b11e4806503b8df6117a81cc4e90ef61bfc0a1503789ba142a092c12d024940d63b190338daa024a818c6cb01253f0e1e48fc2a03f407c816500f8086403a817c069010140b605f816502850d7632f835ca0570424086802ea0533ad405450278df61b740545025817e050a811c6630ba5408633585d49d7f15ec75f501f8dea3f4280ec0230101045608a8074a037010412680df0af2127420d501980d200ba80bc66b0ba11ade35b877aa02b3fec2085013866a0bda808c437081d3fc61fd8583086e3fc2807c5cf1dce3f42375c6eb0f79403602a8ecca0171e643d65009830a3bca803c4dd0ef54016241806f055a02ea801c4b30c0140060bd803b01313ffe028841a9feb11742864edf830a3b7a7e8c4a708253ec675984e30286005439f4fa789c602fc0a24f6f8066024a7b3c051096e106a7aac4e90f993d2e02a80a89e6b0a7c7b84f2b824204a418d4f2780aa3b12786c48300de02ea76fc0c501dd3afe11782fe9d3f0adc75c47f783861e843fac00901511fce2de82b70bbd1fae241806f01691f9e02a86cb1d6a3b123f2c0331d7d1f7e16e8fb08fb312147b747d781163c9a3eac08f1ecd1f4e0ac8fa68fa3022c7a546b5807e1ad23e6c03b1e551f1e3058f0c8f7f0fec7fa47a780923d523d0c08f1e691bc60b086f08eaf18ac76f46458c663a7a2cac6330b29164e3198592881f0fec207441387f6104a208c3fb0821132e31a84ca8c5f18bc32246418c5e1902321c62f0c851a36318868c88570ff4215434d85aa0d320a0c08f028105160478144884b0ff4212442987fa10a20a1c08f028502b604680ac85cf0b4c17342e985a60ba2176c2d305d9029e04680a6815f023405740a9811a02a2213c3fd084d024e0458092812f022c04b4099811602623a7c4851fa11c8e3ab87228e0f1d5c38346f38eae1bca388c7df0e211ade3a786b68e9b1d3c3a6471b8e9e1c6a37fc74f0dfd1bae3a786ea8dc31d3c37047438fce1d0a00cc7e700311c4e3f387128e031e84380422f8f9a08ba3d2c7cd0f4d1dc63e687708f331fac3e847038fe61c0a3c9c7990fed1d2e3cc874a8efb1f1c3fa46b38fb21aca3b4c7d90ed11cfe3f2873e8d5f1f9435747798fca1efa3bbc7e50f25178e3eb85e28eeb1f542f147738fa6178a2bac7a50ae9123e3be848e88bf1ddc22f47438eea117a3a0c77908bd1cfe3b9845e85ff1d0c17f47118e820bfa358c73f05fd08be388822e80331ac400c46b78d6e0062359c6b300311abe35780189d7311cc0468eb89ffb012c20c4f3d8c6e3cf27a3c4991e8d3c0631c8f0088671014219442d880a10b2347c6390d1d1a4631c86908937101c24d46958c721a52323c6370c8d096e31d825a8b3718ec2cd442f880a10ba2bbc4090aed105620184148837100c20d441988061062750c63d1d41134631e84d089b318f426c44d38c7a134a26bc63d09ad3d4e2018f529ef311fc7bc4ee388063b8a3e2c49d0a49) (ReplayFast.packedGroup 6 0x19d27cac4071f293ee60ca84f108fe0274050801d00423ee40a9522b8c4a404a865c159219548a60c686e4a11f04640ac908ea44f01d40058248a44b099c4ab522387fa1374237873e9deb15e420a435d89ee3bd20a5c14b06b9405680a8410884f10dc213453b838211dc2ae84dd0a75488623b80a8a43f12748cf521d8922134290dc0631ef2012c226914d2433084404050ab89ba42aa906c2970131472e23e91ca8f430adc3d041e7a41a079c8675217813a11fc7bf5215818a053260ec17b02f23072909c64d0ce9484630a82ea823f03f408f4f038e8a3c0a693c7450e61312e6938169189509c60398270a41f1844175520d8c160ba2905c62505ed482635490cea40f193479c516187a21a52346c69b0c921a327b7d1611edd177e23c85dea23300fc88c8f2521b5481624e8412a407193c34652018382365284fc03300aa427c03c51fda3fa050a8ffc05d00be1c428fec453015147ee8fd8d7102d237328fdc15b02ea364a8fcd1f902b6058469c51f99a5e05b46b851f78ada14928fac6c300e947ce8f98cdd0376345a8f9c1c3036e373a7d6c405080e45f2095c813005d04361e78081010604347d6812b04ae0c6a3cdc2cb1db2026229dc79b0a751e860e187a11d6202ba8f8c39507e547be05690ed0595097612e8124a3db05d404b51eb85920c9416546fb85521bea8f4c2951f79479e04085b500fd41ee01e907aa3cb13c478851e38cf618028ecc4eb08fa47627b4c4f1032e3da28f0c267052e0b3a898c353029901660c7913080af015c02c51df80ae01d28eec06f005d476e293852508da19ec33c84b11f2947662b38552a3af063477451d5a01a0adc8e947d382c606dc1ed81190fa545de23b9176a3a743b416451d1855202823e9c7d3040242547a551cf8552028a8e6c7df02a53aee0b88ebaa39715ac24451c9866a0bd22efc5df1d8945468a88154a38f01a404151c588d200ba8e1c05d037a02a28e0d06f097a03ba2efc6df0f92177a8dfc47b088e01a4218479b8f361b8405442258226156411251bd808e027a8ddc6d90d9a44da8dcc1951fd546de19982f4a36b063c37251b38186048c0794797816a02dc0d982ad0f2d46c624280b4a35f083c3f551ad8ce646ae2de8f58a353094c2cac5710b29469e1cb8680837f06fc7a5428d86a60a327cdc4fb06ae3e6a8adc47322b54696271815f02853fa60bb855d09ba3fa28d1c04723430aa404f519f807e103a8cec44f1ff9466e21f8414a01715c42e0900b0c89435e26e87771d6a157484681c100a6435a8adc7651d6a018421380a90992456a8ccc5670911465e14f80948f8b055c3e251958ec215542e65193821e134a8c8c43f082d3d3e040842f020e3d3a819c50d20661e428c7c1d30fd5455e8ab8096a23f0c8488f518d8c3e0cdc17b510b832a442a8c5c7f70d9546267848f50a30f013c20d518580b610dc03b405980b21cf24efc2e513bd460e0ad9132a30301bc241842ea2ff0bb439987db225945f608384d49f373e6c0a9517b88e6109a498c9111262035449b517980b61aba8bbc1c31e95324e1508098991306840504a51835203c2320c6090c81293e28d86230cf929362a38a4b87a61a5237dc1ab0145051605f803b0df60512523cecf192529166f58c889417282c5228531148d29265248a57149a0d845284a499492293c1b48a4a94930d941b88a48a2e703a48b9507185520eb2823c03f01293d0e02a8f431d893b3e14f8dea8fef3acc75a84770fed38962088ecf049937de83891650db2000c8234c8385be08cc7ef46fb8df61b4404c4c7598ea320a6f0c2a7054a37826f5cdf71c4a0a846f54df785360a5c6fb4c93a2de324c8bac29518fd45ce31582f8814f015405340af80c211cc0575171853645aa8b7c29f05320a7463b50cf8c16433a3f7c6bb0fdd45b63a287e8a2d700fc796840ea2d3015403c401f88d6028c00f828e98eb0a8c63a46b587f61ad28b3c2cb21da3ae28b2d07122c73ac43d0516180aa40a681486caa2bf076c7bc515d853e17428adc1b30a9d1fd63fa8142a2b305ec89b91579daa142a214c0610851455616587270e4a1b3475a80950002029a85dc2b72175454e0ad829f012d45461ac835b0d21043608681030101453e01f9100a29b11fc244514b8d1214f28a4c01d0139451e36a87ca9eb33d6404c442780c2109a7d3cfa701be0da4287502d89c640b28a2c78d0a1d450e2238488a2831bfc3c8513f8f1a142a89ec1c9016944ee0e48f78a2731b4c36f8095000202a289bc03b02f6024a89ac169226700fc04950b78232056405f80db0dc63ad475990b6a2630314788c35302a519560398f108ca7194c32a846ca25f0684292512d8c16190a895c64f1e7144a60378483016d449e1e88f00a24b1a6c891c3b707cd44862f385eb0a86134c1898692a23f035408f4f159e2a0f9a88ec47b088a105420b859d003610c27c9c4dd1f25439e04681c309d2439c054511b807a44661528094a22f00040494593a016164a88ac1950141444e292852b09b6198c888c73f0f6617427a4c4651e9215341e98690a21f1c8439b43cb87963bca886c18b221713c4292510988d61492883c04d034e028a842c0352109400e25d9002a20b13dc0c68ef2a20700cc880c175012543fe76985089deb061477a50fd8d661b3a87dc48503a6))) (q (q (ReplayFast.packedGroup 6 0x48e024812301ea0b8418d524f89d606749275279807e05fc93c8f058cde3e4a1dec0fb077a3c129a4c66f0a213f4e2b38fd2a68f03140c280eca34b06dc8d25345871203d29a1c449085d4d0627b80588be317c425e533f82d22fe28a5c47909d2070c8a5533d868604c299dc19702a60e349204ef3831e3bca99cc5ed0c8d4cde24281db016947960cb91e4a66b3b1c323861d0a510a3602c846b05194cce74881db1b314cc634b81e6a65f19b41ef837ca65b1a1c7e3869f0d42271a995c2dd05be0a42994c1571eb14c9e3319274a64b19b495952c38b064b0a991cc27086e39da990cebd185d3c968008f251fa14c7e2c1900ea63b11dc39f531b8cd64aca956d2ad0da5117e22f93199da6143a81dc08b09d240ec83153178bee19f298ac389051d4c4e3358e4ca62316f42e6530f8ada149a8adc4eb22b54c362de930b8cda05e47ac53098b061e9a983c17901311f9623c80550d961b3c75a86c301523b143f28076a60b089c0818222a6070a9460453018f7e302227cc4f902a9471e22491c69dff049c77f51ad82fe46b23f2c0fb077a0ae43f252ff8b06174a97ec6cd0eb61f1297dc1751f894be60ad81bb25213f163358fc4a4eb00fc2918527093a055c93a45d98c6218cc2ec52f789e2065c293528b809204360318f89021a3de27ddc191251534a61488d291f7542862b390a081ef002c07b504382c24b6c82152f5a3520edc2ed52f3852e0a7c70752f1852e383a0a8c18b02a14ad606192b4a5df05ec3358f589fcf10dc7f340cf819e01da976c46f24e14bae0ec8f0ca5d30f8c10442078abe0f8c10344e78b86139c39f52e782b63f82972c1f505954b8e310858ea5c33b6c8cb52df834614aa96ec583203f138c80f5233a46628b296dc47524e1031e06384bca5b311d43a65141a5a2450481652d79eba175296ad0450f1a4b42919c01b003a07240c39232a5a702d401180ed06620872968c4e3094e059428552cf89aa155a966cfed1d114afe14e808f09c64afa7cbcf97024a021a965c2931f854b26339816b0a19161e3d28586a58f0eb413e83a6a58b0f0c1f74f9f82ba04641728f9ea5871044960cee70ba51e8e2de90aa8e0f1c1c3d150e38b7a11c439f47438b7a11c43a1501580723b442c1829904ce1d8c80a86c921c54afe339874c8e571c3439552bd878e1a5295dc6fd06f94ae62538dcca56f37343398db8a56b03140f252b38b7a1742067c0cf0d5d428e0c690a2a56316f495352af8ec24ab62aa85d4a073023c81c52ab878a0e541f64fef8b063fba954c5831bcd4a9e022858305323fba952c1ab1be5048e0248123018603ba951c18f02a54a86081831a9f7b0a747de47a78b7a3fba2ccc4490f4e16642185005859606cc8025277890649da51ec29d1479290624281db1482055294fc40d0a1d4a562719294a53b42cc63d529b87c63e3c81051118aaa40823a6c5bd22211bf63a687bc8df3046486586fd0df24a6638c92278d86489a94bc01301bd4a560af850aa527023c27490e187f64382948c3e30abe0812947d2230f0e3fa2064c0c902a94a360ca928b89e214a2944c0450b0642cc38d8248a50f15542e95285811e13a481d90ca9f1f4a14167401f85520d4c0c9801f1f1e028a942c7b50e4d4a060b89280a50703140c680eea503129c81b415189e20542938c08f24e140fe27b903ea4ff160c14c85cea4fb4334236527b8f6a42ca852c3e3059d35ce0bb855d1fd21e247d24d2589e24292378c6f11a4a05b40bd8d729a4b1bc46928d30a4f33b5404c41df80d6077a93bc63b0c7a01bc2194dd7839205426decdbd02fe375a89fc4a7227e411293ac0991e4a103a37ad0450dea40b2580cb7d094e2c02939c175206d49c6274873ea4df0b8416e8152a4db13c402c468583160724520868489f313ec27c526b80c63e427e1c28f1f860a2a934c0290299499e24281d3017140fe06281549e9b3d3481f5265804a3aaa3b3c4750ecd492e0818130a02b011480a51ad854e46b2873c47721cd42460ac9090a04f057c813501f8086407a7d8c08f1f611f663f587d8a0eb13a483a414582c205127afc08b1ebd4926021924aa36700d49244f57806e3d5a213c473084d079e19181e6a16f00d485b4de1853e3782827c3fb209d15d62008574845f0b5c117448f87fe123a7e8c0431fa11f1e16987c68d1b01248d943b7876e1a32214c4730851480e1dd9202a28711ec8a1512d864644b2895c3bb22553fbe7f78410a4c7013c20b50778b8a41da8b9c33522e5041e0838f289e8f18f47a3526193b226c435289daa4bf13c40c585268a7f157c344853ea4bb0f8c165525b87860afa92cc33107e9495e2f58646a4ab012404052538092049c76f50fd85b20b5c01f90fd2265494623d84471f39493e2b48524a10300fc84091368f8b467c3e291328faf0fec3eb524d894e436a925c2d905a6129c06f524985b20b4c923c11901b149160ab8eee9ef706447bd4f5785ae0b4c7ab524385ae0b4c01e8244a1670a64859524189e2065c294434f83120d3a0e6c1cd09ee06240a7523f8aba13748ac47df88fa159c3ef4f9180923e4291ec2b71db948ee1a18646a47311ec2175237856e45923eec7dd0e8d3d3e023806908f6111c7a75235805a0a2a919c14f08c602d228ac51508d948c602a908ca45f1394916c6bd0fd2) (ReplayFast.packedGroup 6 0x48c2834ceb721191f6601f90692119074e2b384eb03a6499c8ec87d927df449c85047c589d61f129f6c4f1278d41ae01c906b1ee14fae0e090d4a7d3196434747d7893a055c3eb518b8b06462a8acc4a722b1480612b82bea3e710fc6114fcd89b6438a112c16504493f0e3f58fcd016909368f98d7124023332123c03700e900161268005048d197e32f8fc29dd73bac93153e78a8a135a9f2d3190f714f8e2b0855f1d0d4b0e02292c2a7c3179c2fa858ea7bf040c9eec54703c94f1e202847b08d94c4e1d883b312fd297e0cc8dd48aa311f42b581d303be02e42a88a5f09a914ee23b81750a75418e01280b105213ac68318eb122ed4bb609982209df7188c77d518b854a4d62867c4a7247d3f2e24a849302a529869cb81692315297e2fb84f32776154a2a8c54f0aa213d49dd4a5d94ba4c4c7284a5d8cda3f2a508c35b1a51283e3058f1f219d28365068a5d141e14e45304a0d94be28342978a1094bf14c42998a5e8887012c22180690109484e1b49212a5570ff49764b0d841a4aaa3f9c4790fe50f2e06283ca877705b458642ed8c2e0bb21a4c3bb069121f64fb887c8933043c9e3410b82161262055c4730155476e0d491da8f2f11d43cb47df89d61f7a805c58120153cbe0228f2ea19b11ac86653db8cb211b29ecca4d22c202e29d1d3a30db147d63659132a38f16749c8511784ce00cc83d8ead0d9e002c8fa50d7a37e011c2d291c69def12cc7fb453ba1ae14ec36591169dbf13c402884b71ef63bdc1088edea7af3adc88153d588ee023475a873f001a42322ccc0690b314f4e2de84750bb9438e1fe90e29f6305a423c81b71f621b2c88080010006409a0eec1dd06b240fa03cc03704ce01e2208c4110f1a14329e8c5bd21ba42ba9e7c55902ae14428aec5bd22b917ee15b90488bd317ec2f484c0a7330a942de9398a79b127488953cb88963d4a86ac47921a94f2622684889f7f3efc36e468588fe1a129e3c54520794f163398e54844b010c112501d803a407290ccf7900c6486210ec127033608729e1c29f27830a946f34ed782f63b5c80053bfa0b203b29dec03d01294eee1e886909bd737846f54e15852e0a7c70a53b9992a378e6f18e64a76f3a3473484a71acd4ed67138e35094e35329d9c30f0bfe134a9acc03f26b202626f1c2a5053e378a81ac03f206a104a8e9d1d31d8942660b89098a10f01e4054c0a9210d4ec605a80b90036096479592d31e994ebe2ac914ca17f49cc0ba90bf0f22000427dc6d522010d5e27d83569923324492053ad830e3faa067c035019d4eae22691caa49f12dc92747e58d963ad480687e4a3a306ac8e853a9833e47429d3c1a51dd14e962de8a3ca33311f48cc53a38d9a4e5a9d0c1db0aa53ffe2bc8ffea5f70a7c8f686d30da21554769901708ba4bea9cfceaf23d94d163f5914d0a8a4602887c03301313fd604b86d30da215547698ff50ba532460d480c5268a349262ec2e9221e09ba176c32101aa0bb22f8c5e50be104160818105016931366488c4d02ca31729cec697135d4e6e99689caa73319ac7b0464f816e0f3c05a43498c9e0d229cbc1690125488602a9220a72b18743235393878e0f04330539180de120c218538f8dee050a170c2dd05c207240c2814ca71b12f407a51dd85be0b8420291dca717062c9bb5389856e2eb250ac2e514292dc62ff830f16e2134c8c0538782322452587d377161d43b687682c693eb0b7416d89f513e54e161ed880c92df129c4b7538386de286a9c0c30d06160b7c16e82bf05114dfe16e82db26fb264c4cd8369135d4d9e55a826716814d7e8768fbc9f17257411f8992974b100c0278f5a962b0b741708b151f162e92875c04126bd40660239018964b43ac3654b0d82ae05ec0b08b2526ee2c3280cc2df05c2101480c4a4189ee29024fbc06326cd27d64fb836913e94dee0cb9376a6f30c041878134a4271844909537789e249ba9bac0ef066a03d27f0c15b1fc14a8e0ad8bf8a04715e481185229fc33acc96d80151fc10d5e06283572545486e0bb921aa6e742ac3655371854e4c929b7d03d0a514db60b88c96980f06a4294477d807a301a355c66d264a1aac3be87b8a6b34d6436750ad8cd6158428890ad0f2143de27b81db21ed1e560dd90cb09d21e5237ec16f05ca0a8c33686fca6d706ec7aa4781886e1e02997c0c5254515d6271815f1f8908b61168574a16342c43de53118cd64c427fdc05b1da23fec84246fda65e1bf42ea536986a606c290dc6730a2121f690d887c8e371c6c2e753678806012c7ad4c93807a324a9b2cfb10f0d21f6025844d021921de43b823f10f94d8e2fb867ea6c301040b782e501b14d7e172824aa6bb4d74627804118f14d7601e803b1a85077e24281de8f2b1bdc3ca853ca6b711d494253598eba104a9abd1c9010d361e0b08d86a6ab040c8334baf975a2ebc18d4b29a6a23fe42fb85e709851f3e3e7816702fe34c2593cb2716520c6a95cd2b91a714d4e08181e4a3c716f43e846798cf2478a9a8c4631ff23df4293534f80aa42129a6c39b01e54b462538e888f8b0cac2b386cb0eb21f12112d0450ebe3b4c37484a70dea02fc96881b3044a036a91cc069088e48e29a5c2a11c1d456e0d98f689f23034c20747f780d2111c7c843bd82d21fda195c47d0ace456a054c32b00aa3c9c05482510779)) (q (ReplayFast.packedGroup 6 0x8d615b84790b7a17743e086cd0f6a29d455f90b31585029e2ce85a30b22029c55a8ab915620adc23c85bd0bba0b443e08a830f6a3b8c54790b3152d029e18585f90d221f7418682bf06020c3c0538baf176608d45688f710da61cb4186830b057e0b7c16e9381052216ec9b3845506920b2211ac30b061e0c341808baf0b3a168c771936716822dac2c18960803308d421a8019061a0c2c15f844b15c208f455880a7175908f6186830b057e08f455a8a970b7a09be9538a8e847b2e34053c055056e265c05382cb04ce08f211ac0190fba17b4180823515d62a1c57485bd04de2af401980950da615542e785790c8e16e2137ca8715d22bb42fc85ed06160c049c082a915ae0fbc33f8ad904ce267a11ac30b0bf21a4400c87dd061a0afc2f6830105be0c3c16e8235056e4e041488ab5175e2ecc2dd871e846b08d400c830d06160afc3a38ab515722ac413782d115064ea49bc42d18b7a0b423a3c30d06160afc05382cb0592099c5c6823da01a1b6436f87b50f922d0c59f83e326361fcc58d8b3b0d4215b44c3423580320c2c2fc86910fba0c3415f85ed06020b7c16e823527020a442dd823d056e4e2455a8bb30e3f0d2422a8ad105524d9c1f7867f16b619b45184455956a00cc04a86d30e5a4d9c167434985860f745ad82a915a200cc7b0869b12cd08f616e82df061a0c2c15f82910b764e0411e8ab515722ac413782a915060b46547803d1ec24ef4369872d0f920b2c34d87f284df2ac455c85f90bda0c2c1808a9307de19fc4e6423d814e0b2411e8982814f015418585f90d220c34180830f0e4e1c943da8eb5201a029c7628baf176606cc22a8477202e2e9c8ec8b9a846b0c2c18682bf06022bac5748aed150e16f411a83ef07ea0b7c16e938105220aa41cb839508d62af498780331ec219ac572423595d60c3418582bf05be0b741488ea915ae4e045438037046908f60398918846b2ba42fc85ed046a2af4154899c846b16f457682dd05b63d8404a86630cd61b4c6c38ae50aaa0e9c79690af0a3a3bd200cc7dd061a0c2c15f85f905be0b748df8a6908a21a44148801915da2b5c56e808708a23aa422891bf0bfa17e42f680ff0b72163c0258417020e293c4d289c10d36498200cc30b0bf21a44228830d057e00644d440ff8bda0c043234019856e02348df80710bfa17b416882dd05b62604043897d131625fc4c78959100e0c9498983610c66094c1a487470e3e47fc388826f1d9a08fc11e82350db2262400c858f01fe012c20b8107130926a62328451237e2d045bc8bb314da2cac1f189a58bfa17b416d80871f1626ac4d089a90842163c4d2804b020e105a536cbb306160c3c1868301175e46fc5bc84510bf217b42ff8f9d09aa19f45cd866b138129a63ee830d06160afc180845107ea021c10d8ea92655273e4be836112fd1f762d285ad0b661f724e6c3dd0cda29a24cec67f1b0d265e15b847923a51f76186830104f246fc8ce830b0bf21a4412f82bf061e0b7416d89cd14de2ebc5d98b4116d6160c4ce8997139e274c53683230c161f741a44a6f93122d1456d858315ae29bc59a4adb95b629bc5ae4b4595d229bc5bb49cd96a22cbc5a28b4f0b0626264e689890bae274a7f3ce51263e2d527edcfdb1fcd3cb656b90b315b51d361fe874c9d432cc41338a9293db438c36549eb85ba0b6c4f58363270527ae16e82db13d60d844f64a6f80c211cc15b91d294d7427c33a4a2785ba0b6c51382dd05b60d941b88a1a93eb19b44fa8a6f06ce29aa58ec3dd07c62c72654cab919522a4a58ac69f102d29d68cb93bd007e2cca538d38907c645540d981b703822c52536c5f90bda0c2c18082dd05b60d7c33683ef0cfe29d4536836114e139b60cf8eee933f19b41ee8a30933326641b0899e9b0f2bb456c8ca987ba4dfa637c54b07a6043c34985f709b131ae4e389c90d2e272a3eec7dd0c85275601f8f2d082519863308f94938326d44ea84211381316e34b8966988f0f0c1fa4289851231ac9b68c4e8de31bc46238c6318a605646374c5798be325c0b28c4e8dc73ad43714c499952325c2c18c7c988f311c62b8c48988f05c40af8c4694ff059462d4289851235640b68dc0851305d40bd8d3684b300ec53f42319b0e08c412c82889c2b3854654829918f9361e11891c5051d31360e1914092ab11dc81d493b92aa24ea540c4a71a5d29fe0bd913720fe03821a5c3b90695210e421802e826b01c409a4a099282250c34b893e940f1fc490147e18fc22806196825104dd27a675089e493871a8c34c8a06937f00a414849bb84360fca4aac15713d226ea4a7c9bf0a662554297894e8a6714c429989c293ff0f140f249fd8d3a28223e7c9fd13fe1a5c50040e581ca472239dc73b14fe1f3c0bd8d8694ff1cec62649bf939626fc29c895094fb29f47248e5094fb19bc3368e6c94f71a743518a808e7729ec39d8c4702d6314a39dc1630e7529ee0bc87ce93f729fc53e869914f527e6234802d05211416283850511c127a62838505137127964f289e793ce27e429c8a0093cf14cc29889fa93cb279c4f2852f13d124ee4dd893b0a0224da4ddc9411376140c4e4509fa2da0d22054c03908ee427c82780930d9e1b0c3658eb5006602a23c8c51d091113ee23593bb0aad133e27d879083bb133c0ee85989f2719ac7c952678dc2) (ReplayFast.packedGroup 6 0x365c8a681d31b2a360421a856d0116465c14f86cf0eba112c6c48d9907f6103c2de84752799259e344896693d705846bd80551b0241ec3658eb51d9a366231dcfdf24f910b631e863b0859273e8cb8eb71d9915de27684ef1fee105425a8576939b044c4e3c297222d15de231846b1fbe165c2bb8025086127160b0817b1b2526ae183830303d126a606b82ea934b269452b869714a9269634f869b14c5267e5338a590d4a29924ced34d01dd263e02884b71921263617282671c49262e1718004870f0e1c14749898646283a4c3c6230979261626e866b210517ce13380370be5260e05f84e3094e41143ac875f1d661ba47698fa692ff194c7be45498a92464a4b7c441095e1052382c2550bae19120e2c3b91e720714382874892b30944161826a88ab137422a49198b7a4d6a403c49d1de91f9e14f90af0f661ef475a86d51d9a00048cb444980d2112404247dd8532388a3bdc29904ce47523a3c64d06951c7e8b191768daf45dc0e184e9017e1a0e9c786d88c8311f4279846c8c3f121c4e34607852e369a2ffc477056e1a242f045fd8c9e07922f9c05522d21b5c76645ed89ba4084335855b21fe1ee22cdc2a51ee1146622584188a1319cc8194455811a4c72194c6a906510eee19e939486530ca40fe8f150c810da61e792a0869318441b882e8861f187491d430d8c3e0cdc17c42758c0e190a032c27500ce01947cb42758102020c13a81248617146c25e42dd8b7a11e43bd42d19d6e4882105c1a325d9048e15f8290803300640918b4f165e0a941518ac10416388a11ac2130169048e0918019046a0a6414e8abf1662082e00c82930bf217b4185830105ba0b6c10542358246006414985f90bda0c2c18082dd05b62cfc56782951ca2082e05081ab033e19f41fa83a48247006414f8297167d03fe241806f2302168c219409b8fce3dc200ccb851692006404d820b172a0c0418583f50bf21a442fe830d02460f8c97d89b105a21b4c396925d055a3e24894859b01fe1152091c30b0bf21a4418683010be60b6c59582350da61d847b88a8d13ee2c7c58d803f21b6026424e81570776048c57942358b7a0c042f6830d0aaa1cb48ae90af0af22c6c93f8b1f233a09e4546864704690b468a993bd012e055c5878b3a8417082c5ca426f88a21222105c019013617e45a485ed04161564243856b0ada19f49d9918104de2df49d9918101160c3418583010be60b6c3358b8d22ba1ecc3dc87bd1da61b5480082d10a121434871849d02ae2a640918afc85a3138c26e8aab22762c4a137c30d0bfa166c9d98f350da615545be931b0cd627045bc420b8032026c18585f90d222d242fe830d04163e2499591290b763aa42cd8b8d086a112c2d8826f00660c3c7b082d10bae1a644e2426f84de2a5a187c0331ec2272c35189d88417026c5c682ad00322d2423f85bd04161f043b3914d088a15445c1420b8b7a1b343da875b1ee2405c8ae93710cc6122421a845108962a945498a97243e4b7a04dc09b158d03fe2eb89aa813700645a480ff0bfa17b4186830104f2026c15493a7098e02842c781ab061e082c9128ab0861f17b42ff84c515ea2ccc4b78b3a841717b42ff84c50416489454b420b8b062c0452d409b861a00645a480ff060209e42fe85ed0136027c263804d0b1e082c1878ea116622d542c18a16861f0c042f685f906160b7416d867f07de2922105c2db15622cfc7288b0704ce285204dc30d00322d2407f830104f211fc18582db01360274774801b004202dc13f846d04162ac459f8e51160e099c17289eb07de2872105cb49003203fc186830104f23bbc774820b06160c3c2de834915262cc457b8b551fce4a9c5ab8435086e13ac5b843498bda0c3418082790bf20c2c16e82db069219fc1f7836907ba27d21b4c68315710d26185830105ba0b6c4f583ef13dd082e2fe85ed0b1e0c341858301061e0b6c9b38baf16822d6c5858b6b05ca160c511409b80322d24180847f0616026c8ee820b004e0d2405c827f08da0fbc28c830d00322d2407f830104f20da49bf8ea112b90da628c830d00322d2407f830104f20da41ee8a2719521a0e1338b428a3317e42f685190d050da600c8b490bf217fc72a8b1d246606842a884fc869300645a4820b061a17f404d91dd0b3603fc18082790bf217b4185830f05ba02c48318b0d0b761a4433f834906d2289c5988e55163a06640d0820f15ee2d5c8a6844b1fcd0da616e82db0586273c750434986924dfc750434985ba0b6c50c8a2b145e28745198a310bae0da45ad420b81360c3407f830104f211fc2fe85ed174a02d47ad858f161a2054105871f0b062ac4728834917611c7e5b68a9716aa0d261ee826710bd082e2f685f90cfe2cfc5988b4307ba19b446540ff8bfa17e42f6830b06023de44fb8063237a011c7f58b0d1eb60aa42c788150e3e479c3488b430cfe082c07f83488e3f17e42f6830b23ce1a4433f820b01fe0d245d8858316d90d2658e88c911961a5c46642df94f627ea053c0331fb6025200ccb49014e0062168c987131a1a744c7423d9ee23abc85740a7814e2b8211ac26723c21a6c3528a3e814f0c342fe859b08f616742d1859106160afc180830f014e4064034919d085e08d45d88acf14e22c9c8e593b2846b0b7c16e823515a22d045b58a750b061b4c2aa90790b9d)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc3b18293157e411c36786c3007e1f8c010802b0f024614699879182262672280cb19162e10d421b810d17fd039e3b18293157e411c367875d004e10140ad8501093a467c21a879126421ff407392548f230a4c55f90470d9e1d74280849d233e10d43b1815b08c2297c3c887fc8a031d8c0ad898d05262afc82386d10e1a1f8c2808a2714be0d7c233802708c202d43fe881103660e841cd83950716148c40c8809101a202c2ac860f063a484c10187ed0e6a3c8a52fc0e5015206b43fe4a2781ca02a420184ff035a4edc41e45018ec6056c1498abf0fc60d7c066850113aa20f41d0839b072a0e2c474889d117e22cc306831d05d60ec45134501804200ac3f1899d0a021f8c2338409080e3a345cc8b950cf2301a280cabf0526411c3b1815b131a1b4438687e314be14043fe83a11031297e0ad8113004e118410181b30169292e0ed8982931b101473f8d1d0ec60a4c55f90470d963ad401f87e3211643640d98d9b1307119c54b47d980c21f623f2c0331e851f8e05483f31c7a39549c287628faf0394653438f871e0a3a3cfc021013d039607280a90042027c04e91f110191d8e0548dd481cb039455f80a9080a38f43cf8e5507b61d8c14e8ddc8f3f00848d047639c7a0f6c6e58ddd180a36b43cf8039086e160c4c640e58ec63fac05491bd23e238f407293850f3f297c69f40e5957e3fac8de8e3d015247c43cf82e506be008401384510102020c07285ad1132228c1ed85831bb91e7e7f580a9237a47c471e93851b591d8e8d18e548c7f008404f8395013918be00982448b5f101473f45658c56130a1c9c29f05370adc8394225a01a0a7c75b8f708153100c734856520b202a414d8ac1194e2e5c5c983930072101411293210b5216c42d98e9711aa453444d8e3d1d32218479a823f0fca34722b2c0a905362b046538393102e16bc3f1879f0aca18260168021004e00ac0954565807207b42b285030a023a5c71e8e99053e46aa2d7c6090c7d0a6e2028225264202a414d81ed119e23842d788e70c5e16d4431462f880a101c196862f0fc61e7c2b1852d09a2237c298852f10a2292c47545af8b6e41642d78863113a238c11f8e128727089461740a9844a30bc20282250ada15ac1c98abf26420a6c0f68403004200ac054820f042203bc56b40a99d1a009c23080b508ce00ac5c98b971d26347465380a902ae05a40a78d9a872715b414d819915b10a6e14d8393194d1b260cf809c881f058c4c1429b893a08942018407080a39a473f8c2f00b60a6c25f8ee1097a103c0ab819b030a2b42207c405044a4c8401f840f0ec61b24010802b1f0e41ba14dcb95173211a423384610ada0a6c0d191db15850a6e2028225080639a4990849d007e103c3b186d51caa1f5c14d8a8d01311f5e2028225080639a499087d695a311a40168405007e4c8420787630daa4b2c04c4393880600840cc8f73097d0896568856d0726100c0108027194e39a4746809d033228b410b82191ace366c040843504492b462018e690726100c5688ca703323fb425f4ad188c2122421a839308ce0084653912f013a0664516819f1d1a055c6b38d9b1caa260e0218982958312742338403225e06649db4393872600840138ac1042e479a560c46104dd2afe2018e688727119c010802b157e3954568930f0ada2b04561812701da0e4c77f4ad18ffa2b446b3817b1d192b662018ad7a76e2042568c4030042101c015812723812b0e2338403080e12fc2618623261d2b0623391f6957f1ff414dc467080600ac202817902ce05fc5608abf1b36053c0d98ac31ce23a0403084731c7a00fc14d902901292b0e015846702ce366c0a9926f261e15b432b85250c462e647ca4ac182fe059c2338403004e118489e8d8f1b3a3e742b684350a4a12748b88e3c957f119c230802b1a3e330c5788cd10ada4732547c01300163acc75a8a8e957b0c1c7994ab580d24d0a558c17919252a962758403096a12bc50b4a998bd64d8a54bc02b029e0e2c0aa4a93a12a3e92063c0f1018e03b2547c1b723f927164e28f211ab12a3614d8e3c937f26fc0a94997a4c63b8c24e857925ae143a000c29f132e0adc00092e0950741a47a849eb867e27aa53fc6510c3219fa53dc9c514fe321a53ac0d5147d225619c8f3a91272254352889294e313dc24293a08927124c25e4a6f878a0f0c05c4a6d81f61bbe1da873c86ef0c84068861106ee1bba534c0fd223d14f6830853c94cf14841fb4a6586720fba531c33907d9296e08c917e94b313ac2934a57a40e0604380874894ab4f6c3484a499a62074c63141838302074c0c141c58276071251fc321241d28ce2838d309463035c0698820945f185411f8c5c945747e464a4a279e061cc2511c60b01a23c7c8964a1d86620e441f74a19807a0a8404a4a17a17a3eba50ac3b304a20c9484d4a078ac24d223ceca070f39283e2ad8c4c93f71eec88d49a58096105a3d0c0bf0f41267e4d2899e93ef118c24449eb84ae0da22fdc03f232d13be27786530a510d461a883a6889f012c227919d082e162c2c684af1fbe19e429341d382c205ec6c981d302da05846b8803b13d627dc5fc92511b2211442b6914d199a465c2fd8d9893ef05846c049f59d6a16f439f800d1d9927be26d930e93d705846cb41d382da05846b8803b02ae27144f5856d199a) (ReplayFast.packedGroup 6 0xc04763420384d618643fe813d0a3e0e1c2bc813f0152100c10185f9166619fc1d082388407186431b84090806101c33c8f9514fe195c101823f1bde0d8445a86a1117509ae1c3813f015209b4455831d0c2a16cc437823f0b42242412985710b121ea435d872305d20f74135426d871e02a42018e650cda0e1c2e5813f027a1ff4404860d08060fe4202823f1bf237bc1a481a30352065c0d587371b4a350c6bb935d18f21e9439083e3011e02fc04c858904da1b2c2b99178871f0e1c306813f01521a9c09e84ff0ffa100c73286650b662174433888705a614742a1886310ca18d424584ab0efe1e0c35e86bb0afa0d221c3c13f027a1ff4054838f070d107e3eb85ad12061a94480438f8812100c28f838f25c623d43548900871f10242038637106a23d4350879f12090e1e40a8835102e090e054813f0d4a206211dc2e51c8908de1e89200827f048c406413d8ffa0e1c2348123027a0e3c465413d880602a44358a7d024604f441a88c50b66217c11f823b0d2904f620180a910d6216c53e81230ff20fe420288c90d2e3994466866b0b7216942da85ad118e22f44628421083e108c2e585c9118221e4637839b0716260c4268899115e362c1218237027a04fc35b45b9824602a446486a311861a5c46684030cc639943c88847118a2afc2ce85b9118d211e2e5823f0d2b21e41cd88988b7310d40918403080e10142c884210b7223049f08f1c870f1ff420180a9108e29f41c3839b0d2a21ee55c80a890d738043358dfc90b7100c2028e5d0cd6396a2a1c407080a150a34ac83501521a6c35386630806101c2028e650cd6396c6fe85b30d2a16842d88849047e221c433886b10c210842a188649093101c20288a1115a229444d84210a86227a34ac4050806396c20388f5120a16842d888ff11aa10842a188ee870f1a542d988350152100c732866b1bfa21241c385cb047221a2424c4031bfa20d442d905904711a5605486a50cc611a4016869514bd211e23488190ffa0e3e34083a1005a0e3a34ac28b08d200b49dd865d051d0bf620182fd0d2916de0138461149a02d22d3c403080e10148be85b70b4e23cc46d8a8d1211211630e84bc906b1024201861b0b1d0e1e234802d070e46323cfc0190cf229fa31fc0a908ce100c01084070056211c29486a5108a0c3c82c861d077703b426143838c46130a188caf90cf10a26234802d070508d6010809c8247048c1dd863f024602a4233802b07e608d46238331051247c456b4289824608d4623833106760ce418482fd0c7e0fcc00c80a908060c4443f828911021a8c34b887b11061a569dd848727c216e2144c40908060084203802b073219e441a80ed051108d6091863f07e602a4233802b046a47c456c463f82460cf46238469005a224c1fa43bb8c7e0fca091c02108c2048c2d883bb0c7e0274798848887771a54091833d11b216c42338395072e4c3c015838102a6100c010846109120eec10d899d15851a560918add005a0cf423492c505150c4620193b88247048c3cf840315b508d623492348247008442481230d023dcc155412390920c442348467005a008401581230426086411a814f013a496c14883c1143a1a52091c311015211a4016802715820f1c34892bd0cba43ec091484988ce00ac1c8839507020e5c0a983e90152119c2018021080e00ac364930f0d2a2b045708691138a179c9c6469588ce4c3c0548403004200ac2b5821b0d2a03b44e28847108a1a5c4244ae1908e2114351884095bb100c31f8adba772201256cc39115af0e041cb815308060084015881710321ff434b8a2b103603b4568c33b1e75151e2a38f0695871ff44e2c9c518ad2b065608ac311fa1a5c47d4ac38d3a1a8c4874ac19216243434c88f8846b009c230823490ef188c26242fd8812101412d42738276360a136c27305fa09b211cc877047208ec4514abf8b5616a42d74abb9576243c35088fa95771a9c34d88fc95731a9440b498d931a242c35488fa952f0e7498a4a8d8842396213ac32f04e90c2e311830a94bf243434d890a94970f4c7804a278152232c46486970d46233452688c287070e0c1cb828e931b1a9435388f8920f20b4352882291b311a401692c507de224e1e0829086230c14188488790de1a6c43945438a861342436c6390fdb19447ca4349863a0d223f1c893110d1f5e3c8886e8ec71d8c484479190be1a944364763920e1a9446345af917a236435288da8a0311a4233833d27260fc2101c8a10d4222b2073c1691b0503960e09088815302a471e87d7100a0a7c74b40a981ca329c3f184670056039c054849d26761f8c07380a9093a080c20193b68407119c010802b265e063c1c280f48153080c3f1898d01ce292c3b18293157e411c3688ed30d9e1d740548021233e10d428085af24e62ea45d5810c8b5f2e7c5d1810c8a032afc14990470d9e1d748cf84350406039c4c687e3015200849bd8b990219080e55f840526421f8c4c680e71496140461d8ab91576260c0d9876305262afc82386d10e1a1b3c3ae8021005645ac24e85af186a05d4822855d17e21e4410145af8812101c33c92408a031f8c2d7876305262afc82386cf0d8600fc010802b086e1e048c2916b022612744ce8d6681cf039c2d7898d157e0a4c05480210a0245ac407849d0fda11445ff47ed81ce)) (q (ReplayFast.packedGroup 6 0x7b41e993dc82470dd40ab80a90d4e101409181cd027a04fc10182430a86121c91d81ef0c3616cc2d0850702ca237c471889d119e218c472823f084235e2101c8a101ae23820f7c13f01461014243923b0c06186c2d985a103de035c4248e7683df1014471889d119e218c472831d264608fc129807118b907363528403114e035c25f88e6827f28c444e80d1104d04f620184be8247100c09f40a38152100c09e8157014607340f78203046e09b47328123121e19ac6ac813f897e0c42091c0a3015208dc09f8403027a055c101826d03de048c34d88ab06de0b6c41780d11aa20e9c1a9838685b7028c05481cd046e04fc2d4890303de22ac101813d08060c3c47485a701ae221c11f8d4284e72aec46688cb0d32230a11bc237014618641018637027a055c233840908060084203802b266a02741808f950cf2195c0a9827303a632340b18c5e84e735446958167189d08de0518619040607bc09e8157024611a420184610d0219f47cd865707460aa44e2420383de028c09e8157004200ac10141cd83de028c09e8157004200ac0e6820381ea0c3c07641cd824608dc0e688991196028c09e815701521024201840704da29f41d38e2b0c3a22fc2838202846f028c09e815708ce1864328886d0cfa0c0499a41cd814604f40ab84670806008401581ef039a0c3c29480f5046e04f40ab802103de00ac05181cd061e03d42338529080622ac474836f01ae35446ac850311f6090c1c341cd839a04f40ab80a303de008401580ed04da100c11bc2371cc909b62338403080e14a430e84c2846f02a4335813d06ea100c72483f91b820f8c71441cd827a055c0f78021005603b40918403105e22ac0fc80d106de354469b83a71e0e07347a0838683df41640514183890e16ba051c1230152028c11b88c911961a5c46690c9027a055c09182370152028c46588c90d46230c34b88cd0486100c732866b0cca19b40c18a271099060e457815708ce100c203813b0696360c6c58749074e14a4380818303de1d5c4114237827a055c010809d0152028c11c90c9046e028c09e815702460e9c1364237827a055c05480a3131a08e4121823704d609b41778a4d04e60bf41e88257057e3de413c4273847208dc13589f884db04f40ab80a90146263411c8243149a100c13686a5116e09cc42a426d880622e4139885684d710242038ea505e638aa121c4670056054c2a3814e8473297c352869f121d08de0ab84670806101c4e282358aca14a2051c13d02ae02a42338403005608dc12182db0c4a0e240a9886d04d6028c34f8239046a27141cf851b106223ac0698d56846b055c11a40a38c4a04f40ab802104da028c1ce82fa84db048c05482db0c4a21b4466869d118600ac09e815708ce0e240a98403138a15b4515426b871204f409180a904da09ac340426d85b61894436802b02ae11a4016802105ee233434e88c30a3603bc136901285ef0b6c312886d0056055c01082390a3603bc19a82f6848704f40ab812301520084015824301ea188c1b1851b06ce08e41c1c6390ca200647ca43678806230c34e8b6116ca1fb44664363827a055c010802b01ea188c191c403080e12f2121c13d0246100c203824311320c8c30583630d020d7c89687db0e6626a443b88be86c702a4091813d00320d8c466869d1186146c45f80d70806355a1b1c6510c72055c23384090806101c01586791f2a188c45f852501ae3a9c6a8814f06ce3a9445742438152100c203869f0706090c1b143f9827a055c233802b070e054c0e68f0686c71a0409e8157080600841b18681027a055c233802b1e210e1e201815700420d8e8e789c4848704f40ab80a908ce100c2928243070e35441ef836f06c634dc45688970ad23c1a1c3c15708ce100c01583111d4e053c752838704e6225c06b88b284e70d8c13943879096035c42842438812101c12183110c72006433c431191d6035c45642438812100c2038afb062108de09e8157024602a420484030042101c01588c9046e090c28d88e7070e229c07a836f01ae2bec57c83f8870f02a409e8123119208dc28d88e70812100c20382db071222dc1b18387073e20b40698afb07f319e46a8439f8c4a0e3e19a82f8870f055c010802b070e03ba1c4c6250cae0e2433f4387866a189417bc2f704d711a4016826c8487100c20389870d0204f4234802d04d6195c121826d873a0a3a121c157004200ac07a824284d7239c340813d02ae100c010802b0cfa3c6c3128901114e03d406b8243071a21fc1208d428487100c0ab8467004200ac0a9809d138908de0ab846708060084015823911f218e432880191f2a188c312852501ea239c45385030407035c6ac413d827a1ff41018237231a06a41864237840604fc09e87fd0152205c35288190152147c1cf86251e2608e2101c13f027a1ff409180a90812100c20383870af2080c135898d1cca147431682431216229c52f866d1c5616dc1368def047e08dc3eb426d880610140d181a9032e06ac9ae82370f2208fc6fc8da51aee31e48458ce4846f11a40168236848709ac1214237846e0a42135c13f04061ff409e851f015208e48938469005a3c041e68290847308e447e869f11f108e635486a11219080e09f813d0ffa02a4135851f040608e453f85b310ce1a8443942398c6e04f420484070cf2) (ReplayFast.packedGroup 6 0x203a07ec0e9067a10d409181310b52006431b80e901a60214051846908ce060c456861d01fa1982098c0e901a63cea091c43501d20cf406985a9010a028c091849d0261048e21a80e9067a034c2d480850146048c18781319e76060a091c0e9067a034c042813102463cec4184131886a16a430e813111c5048e074833d01a6311c2d480190c6e02142d98f950b4214041af880102463cec4824123864201cc517825104a62242075c1c31ae1034e074812308ce0cf40e280eb043214a409e81112672034a088c0851035034e1f4835f043200ac075821b04260cf431b80270a86044418d824f2192202c82c802b004203bc233814f027e212c4108839113a04ec0698a32827f0b54015802101de0274233814f03ca04fc0f78507104e214446f832101f628fc1dc81cc83df292409d87fe83cb0b5441e8833103a20fc1dc832101f629d40e6c6351d8104f610c802b0042086c077809d08ce084c0a785590e7604f20e2c1230b62118424440e981d22032091c0e9101a02a440b86a3010a00b40108027005604ac05486a3027a055c0f684670056084c10d814f0ffe206c3fd81c50246202a0e2c0fb0c9a0db40e2852d257904f630482190ff9048e7528469005a19741c093bb05150216042881901521a5c40b41078a8a079207ec33107820dfc1f840858b6216a4042890301fa0cf405188db081a4e5447440858b5203f419e80a9080a1a6408388f5090e416446a80850436311c7d685a1111e23bc47f85d7084239f2042c5a91146121c46a80eb11c60084013802b105603cc06a85b3010a21a40398be6820f16c4054869901fa0cf40838123027a4e54470413d81fa0cf420280eb20b2227409e821b188e16cc7d685a11116218c46f88e50bae08fc2108e08827b03ac44e8131904e008401385b310c6021411f80731811048e46980eb119d041e054869901fa0cf431880a3080e101420688d30b4216cc46b886104a6416444d82d3063e08fc08388d109aa3eb49f380f9104a213c17683bf1d81041e11f831f01521a64051840d11a61834324848b02461aec08382e9104a0d7c4dd41238ae218c43d885e30e0a0b4c16a8889113622c41bf92c4820f1aec3798a7514d20d7c0f683f281fb1a1c07480a3015209cc07588bf0b52121c462840d117903a605180a907aa03a4343869b04e608e424380eb0b52236c474840d120503a6074881881d7100c010840700560c3c30e939501fa0cdc1dd40e98152102420286a701d221ec091810710822aec75193bb0b5223dc2f3865d11ea16cc45a886706ca0c9412985b111a6080c187882900e628bc450833701d60be2091c0e910f6028c098813d0246293424385a903072374482840d11d504f605486a7080a2aec4468c6f11da16cc433832504a20b0c2d085a90b6223dc47a88d304061084187859510521ec43918270826321ec05486a7020e223442985b310ce0b0c0548abb0812101c2d085b111ee234c3198203061e18744148e2b01f601cc45a82d51429048e20184070c3a03f431f84bc820f03a443d80a3080600b40108407004e00ac24381070c7e20ec2d48843081a211441e410790f6121c40780fd0146204420685a9102903f620184070a3a2112074c0a90d4a0084015815706ea03f4066813d131a08e412180e901da20b483780ef04d607e445b83b1020e293442a41078806101c09d8a5709fe12f2074c157015204f44c6823904860f5406683750d4a1014091885503e2060c1da80e9020e229c09888f105a60c7490788b70c6a040439887330cba3c1c39e87030ea64eec29681c707ca0abc3f1418383e203341ba8157004200ac07a88e704d6141c45b83b10276295a09ec157004200ac09e830f20b203d209ec157004200ac9df4131819a0dd40ab80210056229c076831d241e1cc43a2874710aa048e1e9821127bd03f60918183046a02a4352813d01fa07bc45340fd82ae02a44c6823904860f541ba86a50806101c20282d3063a483c39880fd120e041c47884c30c6a179c31393bb12021f8c1d981cd0fae169419f87630262095439e40fd81521a944c682390806101c0fc84c3224223c407e8376846b055c05486a508ce14a447385071a9202a43528d69015208e41ea80a30806160c6a78901083e0b0c9f093bb0fc5060e091818320b2055c136813d06ea02a41ea85a10b6616a411a866b0cd2141c44e88e510c6238c18e920f0ae208fc2c38736846b35548388c528407028c47085a9081a23d20c1c12320b2055c136813d06ea10140c185050a0e05a447585a10b62090c2a188e5119e34b421088de8307055c13683d5015235541d383ad030634ec1f18d4e8307028c2028d5d1a92060c5f48d49160a18dc0168021004e35a441a8583120a16842d985b1079a09f412e8084830741446a741238246416405486a507aa028c4c681ef0406239c0698907071e18a4480840d0305080e20184070c5613120f7c15708ce100c203823482470dd40ab80a90d4a0f5405184670806101c202812309fe149c294826d0472229c12182d3063a18440688907020e23c426186350bce189c9dd89010fc60ecc0e687d70b4a0cfc3b1825502621cf439887e90692160c33b864d218e22da098c0f9020204c41088854839b0ecc31a831d05a608fc12882c306921cc4399873d0ea603e408083e510aa))) (q (q (ReplayFast.packedGroup 6 0xcc2fc42398c2208e229bc7f30a6e435226bc4d71f85197e13f8388846f0a6411b465d838235ca32dc5bd26e5195626e81750aba455a329c16d23c519460b789de8c87198c92f40f7822603da1e9c4b909620f4a320c137069518fe2578fa8877f3ea482f4253853e16f415b84790fce000476687f31d3e43548f585dd04a646a402e83bf0f5d18f686a863b8dc20b7231ac03f053e4ab48cb462f88f242d22bbd2f91e12460a27cd3e90d1e196c1c4402989f200a42bb42d185a23dc2305ca191daa14a22f7d27725d5165660e85948a0f13d4283432389d60c8a2c3c60b0bdd15de2fb857689e7161c6de434b8c7a0d2a147c46b051d073604581cc893713cc24d462d872e0fca136c61704d918a604689f48bdf047452d45778bde2842101c633040513ee220857685bb023416e42df8ab20b7a232c46509f515468c785508397072c27c46218c42341c6e181b71b1918860758cd90376332a30ed2b91b7d186e01c8043007e2ed21b9cfc7265a4e6c35489d886d70dac1b9899a866f498419b939d135918264b28c5b12c5180e3e789c313fa28121b8d32d24c10d969be899906ca0dc44c845fd8232015484c432d8d4e0d9472a41f583ea0cb22fcc05501c9178e2fe80b48b731c2c38486f71d6a1fd21f6c0490b710c1618283ec86ef3f443c683768baf156c26e913e81d7070407545c980764c1a254c1c905b1128e25184a90f3108161f18561040916e6062802e8b6f04ec73245afa0fa40b22d3c0230299167e64f8c95094e31422cacbe502fe2fa22c4d0491ea108860d183e90441161e0ba81731cad15ce68a817f19f915a6801841689a3138c9644497892e13422b2c68321b1037e05f816301bd154e31a842a8a930b940bc80dc8a8f0b947284545817e0dfa0aacf7526d205522a1c6cb226d14a60bf8f048a2b1b64366907b1c1d141e2798ff723391416230822686170c04185450382fa24da280c04102fa0a54172862f052a0b9480d44ef894e2f9a1bfc06106fd139e0c38fa2898b0a6414a8e5089570464628446d823232ea234c4b109723ea21efc4051c7a0f7c711446789d612141c4446186620bd222dc01f19c507a6020829503d1110e1f1922c8027004c87544258ce6013c9318419093a15e47ee921a884718cc31a8424883f19bc4e441e982de07a2204ce9f056e4d7a203c177140d10161ed8fd486fb0a54172866f06f9100e0bb815f17e50946128922b1f690fe604790f487e30e7c27e4021804213ba1f2c021142d0f4e010863a879b008452a43cb804225fa1ddc0210a290ed6010902a876700847ad439f8042194a1c7c02121790e26010846c805f0084017438782d235c21c1d1b726ad0dfe8b1904c802f005c22d871b04910dde253850a86eb0a743398996851f197c147436d82c61b5a16cc18524290b5e16b82d90d5d0d9e0e1847702d242221b1c607208d0d2e3138fb6869348e48df919d049e167c77c8442867f138c3ea414f834e441c278814e85030aa426341e985ca4a5c875414f80420314026814f079607a4140902a866f1a6c34f89d681c3147428d83ac81bb038400180dc865f26ac9aa81e8865b0c9c53686ec864b00ec0e980988647008423e856708da3eac7b690cc863f49a414843159fa60c4623e8aa4861f0f5c39e430b853a37ba180c2a30fb903960ba80e485fb099c6fd42398cea1fbc907413ba5a2358a095cc2b0247374408c8d62815314bc74740a386120c541f740858642288a016c2b7005700fc8394027a1b63b9c93f4021804200b409d802d0056009c051402d84720082015c4870041009e091812b01522c540428621005500860548021005a20340138812805b021430c802c85130e84340402d805a204a098c29d1ba104ae010880c805b008440680850d4200ae1c1881a804f1aa440b40218512021409888110c460084016802700560c8c28d812b05fa0c0c46c42fd8512021409888110c4602a41f78301067a21b440b869d10350a261448084847302142018407061504c6042823910360214204840325c6127417e88130262028a09dc13b01450bf605180a90d3a205c2d485b102450be671392a91c710216042881885ef086c76142f3807e42a2176ce511bd645d452242db89aa043c2a942d588d63d220f7c2a703dd043612e810c8587056c54742c18072461213ac617135109ce203864084e30c944ac426d86423c8a135c44d23e5047e197811e84bb48648a641838076060a12ac47f227909460269282849f11344d24243892e152211cc3c71e0102163318084815700cc0554237806a1be211ac12925a5084601d9042840716f480541ef80764c2a0f2c03b25dd07361fd90fc838b00d49234183854e4c3209fc47509cd0446935928a81fb00dc7cf40e987fa1d0a069c2992511021605480fd010a00b401080270056205c351812a810b121c07480d3010a119c203802708c200ac2028111067222546238abd07ea0f141e0885901760554967824c822303f407480d3022220044078ad1102e1814196813f04a23cec1f983310ff6195432182c10fb61ccc1af8809100a28fc1ca80d10ff904fe19686051e760fcc198835f027e221440f86431e1e1f6c43a8733072a28fc0688836827f3cec18285b724b504f613a80730fc104ee2d48131890e048e40a880f081a204207ec0fd0b62) (ReplayFast.packedGroup 6 0x11e460d8bf907b60a540db91ee81fb303c6c08e2301fa1b8c31741419af6351c60481b70c5e046405f90b702b21b6436e871f093a01f437b870d1c1a07140a082011fa60d84952424d88f207b486b84511fd646f48dc91991dca055c0d58293049a078c1c18545056e43544a389490db209f437b894b10120cb42ff85350a8e358a196d1bd05263fac0d58451049e04b4290895112a60cb48f748099c1a35ec8658d468a8b3b946a68e371c5e15146c0430582de0b941ed89f3060a27c2400c14f214611f42b38f6d0fbd0f0e1ed816f13c22774182d25b07860c123d0c2b7220e0a4c23c8bf5183206dc370c3db23dd1a8e01b805504ce416a310c2fb0c4a18ac94645358a6a393c0e0862906ee13a46ba4535856e10247de853524f61c9a2ffc2b703da11e4310840523dd17ce15b8267201a0f6c14a90ec8a6b37946bc8df11c0e1a8c6a240af815e327a1e5c1b323b102be1e580af18850f2e10d8c43190a0adc1e58ac7159231ec6518c9b0b7a018420485350bbe323c127919d0b1a1a1c257858b0c023ea47ef86791ec90f2e15b847908a211ec91c91bf00ee10b42c88597079617cc65786e1195a4fac85c85fe8dc311e456782b70ace120426690cd0b76177485d87cb18ca1cbc0cb91e91ca117ce2de82990bba1f043e587b50e5e49fc92e8c9887970adc23c8c7f0b7a17741e587cb0e5e1b847de90d522b631da29ac2990b7a0adc75c91670db20f8c3da927f19310c46188824e879731fc62c85bd2175088e2b38a588437019c6e680670436345470582231c6a309c3bd8e88844706647f590d708a24eb40ab91cb1c6a357c73b8e870f42364a10dcc9f00cf019c636822304350da62b38fd307962962111ccdd21ae088c6d8413182624c92111cda718061dec6e8421b98da337429a8223180636c46e48dbf086e086a111c22323323b940278eef21a60da229ac22323323b947f591b906d3055c6b88db11b9234e43d08dce844710d42288c031b62086e2f98da683d7372421b8dbe825b498c28e8eee80ef46742ce91be80cf01dc21a80671fda06842b68199239602747788c891f3a27dc00e8ff9261e188c7a28b2902a60e5c0f54067988601dc03380af977e328c63d877b1909019e21a919900ce321415b8ca11002325465385bd0ece1f043da929c80cf10d42b68019233249447c6824f233a012c90e85ad0106021c033812d22e62b246288c851942200463d821b056e0a641558c8f015e0b941b48a42815f282c8b08a0c80ef02bc03b853483d7088c0f5822680ef3bc403b8cf319ce34642de92a71a0501de644829303420274018856d08f2203c15b880900aa403436d86c300ee044c10f822703660f548f74809834232241498ef1181230844048c2a901f06847788de719120a4c7138e39101311e404685bd07f63b4496187590cc627bc39f41eba60a07ac77647c39012153a29ac0af188614d45df476988f611147ce4535990a17cc63d40af9fda310c9288fed1936023422891991fda32146518ca1194e0adc2de87670f821f0c3e580e90ed21b848bd8535015d20360ce83239fa612c41914481890213ac1c4480ba7560d22320c5e90c812026525854c900b181c6d848019ba24b3465147059c461c1471e44fb89d213ea3ffc2a3094e05f42ae47fd9f2639523fdc01f1ca51f8e3f18e4a83ef129c0fb47f9894e351a3fad16f18e91fbe09882991b451fb672f80611a111fa67c28fc48fc7007c6c847e18c4e0f923eecaad17b22aa43848bea8a6f3ad429b47d785320a7c63d47cf92de12d41df47b1893a3ffa3d7c07312211ea67a391e48f4b13dc1c4479f9aca04646e94493a30606dc249479183920b6482a818506b2118c9d84235816a006c11a478d803e2fea07bd005040101ee133807901ee01ea3c1cc51094e327a318c2971c21178631886330bc113ee04685bd20c2452a201c5830df90a2e14584031801059e0b38bf8885f10cc2d1842e888331441ae8c60877f110421684fb077d1dfe2748bf88b930a9c2e4477d8232351a375c6eb01b91d8e33c83a88eaf4b6c3d947538b4641da3a4cf6d1549126e2208481154a0e3c20b8415003a126c7fb474789fe29ec625428b82ee05ac6b8423384660a2a3a1c1191ab510962ac84248e6f13749ea4377a1663cfc86a41f7817e010c271815f06ee3f4480f81f71df91c8e9d282b70e371ef43978fbc8abb19cc2c190db0aba1d8422e92868abb451486d41dd8902077455a43c582ee157438d43c187820f1481f471b83822a4c9f5470984a619a2382c66d0cde3902381c4910a451be6172817901b11bce14f89d48ddb0a7c129809489273adc86a40efa0de124c07742538da6094c36546d782f6429a1a8d1bb1d3d086e0d1804b082e12bc7fe858b089e3fdc33c821b06a2019235dd1951fa107960bd866b20020794368845d26311ade1f583e906351abe1fd913509c61b5416e441ba046106a347c1270d1d18461fe86108d4b00f490640e781ce391c0b38d8a81cf05fc07346a3817e058c91b4697964a025a34ac01f1c451a3e0cd82268d0736c460781191a9919de08c8d568ceb00cc3be42538e5a1f2475a82528cd30a7c879466585320a7c63c40278b7a009a330c49d0cc64abc86d463b82b24592314c3fb0c764faa056c6d90159184631d8e9e8a6f14dc31445f988ee)) (q (ReplayFast.packedGroup 6 0xef476984dd092a1a5c6cc850b03961a4c299405d805610d418f836100ba3a247328e390c560d4473d405d8b7a00ac01d80cd00ba38d47138393235a4674127862b0a6e388c31384c103120fda02ec5bd08f20adc8cb829f0fce273c36986cb0af2017c02e80610e5a1f2475a919d087647ac16585d921aa2d7c377876a8727389c9d58e3686c300ec928919906c2113c71b8e7907263a3a227d19906c249442278e390a2b39ec28a8e9e889f494401d85bd089e074c29b82b7053e273c6fb80611b2114de7178d8107fa2552227c0190ada00ec0c5925f0cc63d8c5a68e27233a15e42e687bd0daa17242278e2286c315b401d8e3b1d2a3a447339197053e467436990750af215546cc86430ba90c7e6168c2b0283303c54d8a9f0e1100ae18f8c0f063e00ac0f6803b019a029436b9197053e1b4c36581410aaa1cb43e483610a6e4e942a346d798560c7e015803b063e208c707831f0076114441182b708f2033414b907b247a00b436586cf04be39ec75a86e7010e494476281131d1204ec36b4823856e465c2de829f0fce1b4c7b085830e5a1f2416587f30d36384a18fce390b7a38e4205803b27860be480785cf0fa238d43db81d30ada44343ae9204805738ec4178c2d00763a2c2b692511cfa018474a9197053e1b2c0158eb5055a43640d984511f3a46644fb8ea91d2241346cc925f0316208c18f865726a120be2538e95019e3a62284c17f0a110ede16583b71fe50e2e1c58a41035917be15685ee80f7069c7a984b7086a01ea416d3a507b63e3a1b3ce0d06ce35ea3f4ce8724623732385ca5d278a3a3235ad2310bfa1b646a68f85274e3fa4711467d9b6238d485f8e368c272fa40ac8bfa8bf3046475d867d0e16114c3f4448b9c6e45dc6c044299ba230ac74785f91d11108e86d81131e5d0dfe046847724ce079216bcfc91ca9000e0b4806106ce000c1bf420380c211cc01f83fb011a0a7c8cb916b0d6a00ac36586130af60abc3b282d7084645ec214848b0c8a080c415c7ad1ec21cfc3258798905319ac94f90208feb19ac2b08ff4870f05d41c347dfa2321efc1338f2e8f3b1e742b142ed8fea0bb2213c0f526ea1f7c8728a0283cb0fec80341018abe0f8c50940cf853e0792053c039232e1b3c36186cb0eca3ad414f8055011a11cc01590d9084e0acc157810100720fec16b8765053e10dc82880a720d645ac21180cf04d23afa103c119038248c484a82068acb02fc0ac81b70ac9209e2c18c7a904b0f6c33983789047065c1a989be90430704948481f842e3d3a408cbff0cda2fca1e5cfa9102d0d6623e83ca83970d640e54217808e3fac4088217228517ae2f593168c57006402587f70c5648e240ec033272e3cd46bf481b9d06414470d461f8c3e29da40cc5bb27d9205e278838887e30fc41c44815a37a3fac8ce824f20ca04dc533828307e60d92409c19106452046223902e901f4674127862709820fde1a98fca8783013406283c1031a3f92128c3f704a120266f0829d17791e260db815f0aea1e24102480187e625aa3efc0f526ea482a3eecfd31df6088a3e7c56709d63e0c8ec47cba34606ba3e1cfcb09851e967ae90d08f43014422585191dee105a3c8cf0b012d1d26028832e8e3f137431442d382ae0c8a06cc16d00760adc23c829f0cd2273c38f86cf0012178437380d905a61c2238fc7c10f961f24366872f227243c404b46f988fa1e92197d26d1ef63494062819106b20c8c19746eb89ee1f82180ce23060219cc0be82e50dd6174a371c2b70c0e026a370d3d720191b7621f847b0f9e1052343c173054e19063368f588c5710fc8c8864108310bee83282fb0c56461a33ed0971e9519464908487124918be2c193108c4311f41c745ff82be06dc9b292948be70fe436c90f8848305c42de866b21a21e3c3c585550dce4c6c2e6824101b915762c190db05464b022a4d3a50ce64f922a3c2b70b7a1fcc2e891eb0596449479b83b68a8b16f42ee407b806e01ea1b4c47d06d114de23c853683eb03ec0fa4535807a4e62022c0452611149e17087908a430a8c2ae437d87ba05f41be43cb89d61d221e1c39f0cf90dde01e877b06ed0e0e2de82a513f5005e003801686ef4e6471e4361982230c45538aa30dd90c167ae9310849b06cc7bd80ea8283465c36986cb0f923ad423c87f30a6e435434383cb0fb9004e1508ab10da61b3c38c86e70a92201c0098140838b060c7114141807a1be207ec21b015e07b412680fd032a13c44008141003e065431081c5056e0c14133900d0d461b7c08c872d1aa60cb61ed8295058d0c160e281ed18360c145f341c583da04bc3418d4d0ca2388a0a0c4f1032a07b459c8141029e1f7c85141419812379c15b819503da04bc6a3877d003e379c0f683c31be503f612680fd009a4f2c0a086fb038a0adc883829308f20cb402a826723a50cb65fc87a1036e0ddc61541c5834e303c6c08e2700aa18bc1fd86d90eb638e42de90db093a439c0e24141a20e0a4c0268d7b1bce050437d8df282830adc0db84790dc103f60a080fd03560cb45f38d4d0ef6358a196c361065a0adc54e8aa117f202fc0ac9165185213ac23e85671fa60e2429385c5219a12443e14361981e360405f8159216e1c7c24e81c59fa638da07ec0fd17ce354c2f98d4c81fb03f40e2832d82321a8a0e2c0fd056e) (ReplayFast.packedGroup 6 0x30aa015c061088a058408c820b0d961b3c75a86c3269e00ac8cc8e91201a38da015c1c500be00ac03b80cd025e12fc49184a7081a4ed409d87e71d15082e7a88160838b05840e58119041607141108e0d0d4638da110c1cb00aa2a0c0b041c5838a082e030820b003205e2105c161039604640b6807700c200ac06680910c4210fc205812f08f610748498489124206b40d8813906be0d4c48e911d0872293c3b589290e8a19341a641cb80ee0c7a0c5c6ed181d05e623d843f085a126a03bc061237e164491c84c902c205e40c581cb08f201dc7a886d30d961f2475a87770416088415b84930a8a177440c8d9e8443018491c84c902c2072c7a886cb1d6a1ddc105818b1c6d082e23c81c127d614fc71e40778416062c030807702c205b47318e27104239a2105d18902c1072e0c581c59c7605847a886d10e1a05b474888211d31062e0bc806100ee058402f8f510da615540c58e111c763a5424085bb24fd062e0b0817900c201dc02f8f510da61f242aa86d5237e164423c84810b7617642ee82b71bce2d1c0c58e3883131a244e9417982c201840bc8189038a01dc6fd8e650a6a39a20e2c0771cc106267a886d30daa15540c48e0b16fe2dec744818b87f601848df859100e210742de82dd054a44642c187bf0ba608b421e864b09461db20c4cf510d9e1d7437386d50d960fec0b6806124721324038841d2492413c840843d0eda1dc40c58e0f166e0b742bd85810311062e25383fb08f2023486d857f0b0a2e1c0c4873f0b861e64060848e8313137c270877282f33a2c030816100764404367875d1c2201dc73384a721b63a520b0c02b1ba200ac6e98b2116461c246d8411b807605ec82540e988f21b8c6d8406180c200ac0748db10056374c015860700760a6a074c06100563722072c5bd054e3b2a044ce8b01ca3a42030c0890076018471d8e391c6a440436985551c7a4f0c98d4061811200ec03080ab82c239f2030c03b00c202ac4e780d99d164bec74c40ab9d2a3a2474f8eb72201022604480e90156036415b858881b305b401d8e7927d61b6436680d90131022605580e9011200ec08d816196e62dbc3768e7a8237159c275847d1eda05b401d806121163a7c4e786d90d9a02647328b851d9e365c0cb831481d33a640558e7d02da0184085811b0d963a44074832a82a3159c275847d1eda0c44733411b807618c404c410b9042425484640ab815638f4044803b1c7638bc713908b1b02159c275847d1eda2d2418a8e39032e0712055ce2f00c22a0c71b4089811238bc0448061150638dc7a886cb011202ac75a90d9036600ec845847d09d6159c8ec854f1b02042c8a840e9886a4662055c0891c6a022420582f92101022604480ab1d29022607482b3055e02ac5c58f510d9e1b2c3b28eb507f605b401d808d053e046c23980610fb243648e181b302a240d488c857b0b02062404481790182058421584cb0f0a1e642e0873f0c963d8a0b0c2af1716023432281610f5a1cfc3cc84e11c2d0626319855282f30a7c3b2816d007602240608e1d08fa13ac2b3854f099210ac32281611055054608d829f0fb202ac74884a7023602ac0a88e8a82c316fc2e0859282a3127485087c50cc6103431a411b815639f2074c0ab1ea21b2c75a8eb91cf902ae7a886cb1d6a3a7c05580d9853e39ea055cf510d963ad486a8e9f0da61cb473d82b725ca0362044c6e70d66036c117811b05fd00a62f385f506b600a202ec7fd1c9d00ae015805500760224055805d1d16273c71a405d81560174015803b00aa273c074405da26e1b4c2aa80ab00ba38ec74c829f019e408424e84a70af2105402f40ab81123a2401591370d963ad40558e3881d30ddc6f340aba01a3a52053ce391b02389c71a86af1c75022607480a71d1e11dc74a8089005606cc71c8e0f056e0a5c13390ee8113029c07480ab1b2e15b40c5815101123c1c7a38e8f13ca05e47b48e50814f03a42b6805d00560334053925f221a198c31181330da61b2c2aa8eb5278605040d98089003a032c26184190af2174c0b085bd17210586044801d0832032c2b6925f02a2195c88686232716162c30041419e96488423c8e9082674f0c7b840a781d202ac01580550076029c4e78d8081d301748e540ab8076058404986cb02c200ac02a8eb31d6a115c0d98eb1027215b403880cd01563b3471b847d09d6476471c85bd1c7a0f340f7831306060f1c1058e22815715b40158071019a029c23e84eb23b20e2474c83cd1d2a16ec189830303de04cc1108e5280bb112c02e805f9cca017c73340a79d223ac46cc405d805605042b6805d088a38ec74a80a71cf901760a0843508f2017415b8435011a111471c8e2f168e2d2c3df80ab01d2136c97e4141886a413c745847900ba0adc71a405d80763c9c3f286d90d9a1d6c7c89132805706240a0805d005630b4733844d2756093c4058e91093a487473e83611c763a2c14f817b09ba26cc8ab85310d2d062674a8141805605046158e65089a202c73d8e3906c23a7c8dd8e88828300ac0a085bd00760234228836100be467440585790fce0e4c71a8e2f244605ec36593c30131017e7138b6316be1c2202ec31f086a00ac01d80cd06c2017474a8e8b1c762e445c68e6702f6465c14f919d2756093c31586cb0da2189c748849d098217a409b921d1cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x4014802d003218843d08b8116722e6429a8b8880bf18843d0402d9c7600b473e805f000200a42228e9523320362016ce9500c202ac733802d1c7502ae000802900be0184019908b1b3213dc5c8802b1aca2e3423e80ab097612cc1f240ab80563594034c0510896105a030c0011859017e0008c2d17160004014847d005600cc02f8d65171e374c733835d0ad6493c6cc8e8b272e1b342448435087e01842398e7c80bf0004014802b171a35946e9805f101a3a2a02fce951c760004014802b1aca374c1ae8d9900664e5c3688ed30da61c642aa84e302d22e3c5c5852d00be01a4729819b1c22160c4e6816080d30a7c33985090a1e127c20684a50ba640842e085bf0eea158a02fd0151c2100b621b8202800f0a9c9cf80e48007181c6db4001800e0124000803f00e200ac0018b8b17222e345c78e3b1d2a4bcc8cb86d30d961b4438c870d1c22160c88c87bf093a10d40328dd300be39f4034847b005a3ab4125825f04c209941718617087a1124346876b0eda044c2cc8733075e0bac39e83db02e606f410040658092049c80e808701e6097c4c5405f807e465c3658eb521b206cc369874b171a02946e9908b0fb23664748832f207e4d042798e8b068e2094729402d84520b0c1f68d988007001c0008071000638e4016841d237e164471c85bd16962d1c23c840b07f602349e18de705f2411c88c87bf0da61b2c36a843d0aaa1cfc116876b0ba6192c246860f0d7900b60008e2f007e0fec9e1802d00be36c484587d91b024d0471b405f88a22d345a484790092049c032901d069e0fa471e8d81043a1a3c0ea855909f638da016d3c3000211442de8b4d1692012401f8e23005a049c032901d060638f4833866d265100b66f393c3007e02946d8904721161b4c6c08555065e017c71a4003807e000c09980ab25e200b2099c00317122e1402480a50fee11ec91c84471ba213242498d97065e0774744853b1d1d000e15b8479007e0a7c001802d0b2246fc0554007800200fc0158d651ac62c0c57f86ed1a99000e2fd91470a89000600180011cce001c9d58e90800f000471d8e670056374c6b28f8d01b23a52000c003005600040038b491c6e2d347138d4d1b6211f48ce824f1f1a12cc71a8e390b7a3ec43758d80800f0004001802b000e467412785790fce358c5c28b891d1e12cc23e85070fc1001e0158b5f16c636fc7328253053e446c8f681328003000c0158393000e00043f3825f0af246746ab812708a2021a003ce6527563a3a001c02b0a5a000c7138d4d233a093c7c68579093a38d433e84dd101638bc71c8e3b011a438c3d993111c79000e0038141029a062c6e9802b25e6202c8ce8579009611347088d651cfa41ec09380030da6021c6cc871904be262c9a3418b829a14b41a4919d0af21f9c28a414d82821374003802b1aae36fc73387f71cb218447324141800e00ac0a68d571cc236fc733819d0ada049c15b821f044e06cc1ea8141053e45520a6c02b233a15e40a687e7028105366b28f8d1d15001e003802b1cce35941278f8d093a42fc7454007a5e64fac36f87c90e5a1b643da86cd056e070423b802b23da05043f3919722ba3ef43f9854524ba17842bc80070c1a1a2c2b8919d0c7a2d7c91741419ac639947c68e888267351c6fd8f8d1c150186019805500561b0436c908680bf160c072402980c200a460781331d3e1b64366805e826700a40308c0f026630840158be700a209ac20c85790fce30aa099c02900c230ac01f8a9f1536062a044cc090542306a014c0610112072c0998029279601547318f710d963ad40a0904d03663dec6c4402980c202240198055029a04cc03081cb00523a3c5c284291712082c0c280c520ba1e82014c055011a3dc436986cb0aaa3ad40a081b3031e413401482211b261fa473b8fcd201108862de808d2636488c73f40299ee21b2c75a847901360ab402a8141036600cc4e78b49091611ec21f842d0051063e7b886d30aaa3a1c98d8e92805300a43d0413382663a3c1528e0c8267018404481cb02664f2c6f1413380c2022401980550266053673289cf1c4d04ce03081cb026603140288293014a0884117828d06a6063c118814d079e0afa117cecf1c450886153934a8267082c1528132839700ac6a6900d0db21b34015907b1a8d04ce705803300aa0d9a044c03300aa018423c8089139e0adc978809a811301840e5808907f638d426e8e3905ba1b54099420b80663a245308d968113018404481cb9c6e11e415b809b052e3832044c061011211e415b809b052e00cc02a89cf1c1d022604481b3038604ec0e2cf7b1b0104ee0158d4c81130b449e18e3880c300ac61680611aca3a4473380890276394c0e282d1054238420e2c1b303863dec6cc413b985a3a4409d8d9903860b443188e3a827730b40308e67011200ac9368d6481133a4423b803300aa3a2c0448a611ba636640e28e53005635941a98e3b1c220b6414b813a838b05fc89986d11da614a474c4161853e1f7a09dc1b305a101860308c2c80ef4f2c74540619d223a540308d9922ee1b64366859b1c2101865c6802b1aca02940308e8b1dbe1d22030ce91171a2e440158d650f42384474c83570c16394a02fd07b181100ae0b0816d005611dc0e08f6f039500ae03b802b181e058403b802b1ea230b454f8a9b04a6) (q (ReplayFast.packedGroup 6 0x1274026818d015905362de802b03da00a4225804f169a2d249318419093a400c2bc8d4d0d060c020a0c2a323ae35343ff8e27089a10949e4408d8b7a00ac014808d1c6e007c35a8e23181e4a3c86b8e2e82773604099c02b005204cc6bd8d970e461dec6c291a317f104ce01481330276007c728877b1be504ee80686df0e5a0adc01587231c1e099c1964133805600a400f813318561c8c60d41338052007c15b802b237a475c149881f02660f6c1e287231d1e383c6b186f905ca09fc4be8461130104ce15b802b00521f8c202916681cb17dc27a80d905b6153206cc4f50cb20e22015c0d90056374206cc02b00520664072804f1cda112c5168d631ca2383c8e592631b2e0b940208e8f093a0362072c029033200ac27f84bf1ac616dc0728d97030e4ea42818e5081cb00a40cc802b1ac6399402184ff0b6e4ea47288e0f05ca103c06c843523963a3a015c029026600ac07284e309ba36640038e9081cb00a40728c2d275200a40cc8d651ca604ec027844b145a472c6cc836d1d2104ee01481991aca394c73387ff1c21039601481991aca13fc8de8feb275a11441498157033e366474c870b2396265c7488a0f1ccd00ae0148133275204cc01580e50276050423c802909fe023460d91bd042e0a4c725870b0e990506014877b275237ca09dc0e5005600a409984e309ba04ec3bd900d0db21b7c3da872d0f92151c14980a1033e37ca072c02b005204cc9d287b31d6a4034072814109c6137409dc13b275a001c6144141a74a1ecc75a900d08f200a40cc84ff011a43848718141093a12fc9228548828305046108c23009e46420a0c217049e396209dcbf91b2a03a622891ca81cb00a404680e91812438c9d684e31af500ae6f38029026600ac0728e231cda389a072c133005616f423c8029033213fc046835f0ce6039409d849d097e04dc77782fb14ce055c0a0845f09c6137402f8d94828322a41728d4c827700a4713844b24c503960148a2d009e389a015c5bd08f200a40cc808d01ca388c33987ff0056157426e84e31502001c6b041339b62369c0998dbf1ba611e401484ff011a438401384e32572475c6b841339ba600a46d381331b92435c6d8877b180504ce0998dcf0052013c28c85791b4e374c2de808d24461ecc8618db0826700a42259263093a013c28c85791b4e374c23e8dd51b6219ac988877b0f72300c7698feb279e4f22074cc09042e3812072d3a9005102ae2ad841e805b1e1c3d99311100e2612014c001158e328c6528ac90b7a00a4636802d194203945df85fd06fe026c0558c51192a318464783570f410396000802d194213746518ca501ca32541a48c9b0c223212072c001005231b40168ca1194a328c38f8c84805b00040168c9508fa0e3c07480e5194d03a60008ac9158e1e82072c001005231b42b08ca3194a03945df809b18c213dc63d802d192a13fc628812f02e204642fc82410ca206cc24e8435082e00740aa40e588fa00040168c95071e00a46368ca508f2328c2de8ac9158e13fc8ce824f0af212746538561262217fc3dc8c611da613dc86884071f56055c6479003101d00b600080e518a23214000802918da329423c8ca30b7a0adc391802d01d103ce27190c10ae903a6647934118c103960008ca5194616f4653866b104e1aea014c0e5000200a464a8ca508f2328c2de808d190a31ec87082990b06138c807844081cb00046508001194a328c2de8029192a0fec22a87b3194e18bc63d40298002329465185bd011a00a45df93ab069246746508c9b0af2488c3d99311194d00a60008ca300be00046508ca50b7a329c34480291909037e2de876681b3070c2d780de80570fec86e802a8137036400684790136036627185bd08f217cc16e80090dfe4692056c0c5084d02ae7f487370f0d00b6016800d0137005481340619f5208cc300402d836e0fe4056402b85464bfa014c055056e177a003c1872292139a000c0610056001c0008029005a00644068db0805b0004015802d08f2026c0db815b1ede303a04dc061000e000401480190136204c5fc409b800200a4003806100320b4c030802b000e00b423c8f6f03660712030c13b005700b423c800100560adc030829f01362f9c030802d0fce15e40038f67005a11e415b829f0136000461080f30bf5029e04b8eaf22b901860008c2b00c200b480686d90d9a001c000802927962e1473282d3226501860158d6280bf112c8e54007800e0004014802b00c2017c5f38c2b181e03cc1ae829f267e025a02fc0610002001c0168029005600cc02f8d631c720d7480693a31b2d017e01980550002001c014802d0056273c5a48b4d1a9a0d7402f80a680c300b400080e4800f00b400080610156036400380e5984e3a241128e3481b300b400080e91805001e0168001000e30ac3708e38800f00b4000800716be2d8c6108e2704a6440a003c02d0b7a05d423c8001005200ac04683fb007e453c36986cb0d9e1d2c75a873f0d86470c26d80f300aa3dbc8068f27037e03940d98b4b014e0ae481f8ef3068e388c6f080070ce60362079c02d00022a6c54f8253181d03960e68b5e81b30de41bd83d903ea1cf403a871d047e09c2055c02d0056355c5818aff1a72357c6b180ab229d0186000802d005601845f38b0315fe34e46af8d63220602ae1298d4c80c3) (ReplayFast.packedGroup 6 0xbee000857285d7000422d42dd8002333216dc00119a10b660008bda85af00045ee42d580022b9a0e3c001038d0b4e0008d0e85a3000467a42c38002337a15fc001179d0ae60008cc2856f000465f42b3800232f2157c00119610a9e0008cb48547000468842a18002340214dc00119910a360008cca84f70004663427180022f2a132c001198909860008cce84bb000465c425380023432128c00119c109360008bd6849700045e842418002339211bc00119c508ce0008bcc84630004673422f800232ca116c00119a908a60008cdc844b000466c42218002310a10ec001196d085e0008cc0842b000465d420b800233da103c0011a45080e0008d1a83c7000467e41dd800233ea0eac00119f107360008cd68397000468141c58002342a0e1c00117a507060008cf0837f00045ec41bd8002336a0dbc0011a25063e0008d20831700045e44173800233b20b0c00119a505560008cee82a300045ef414f80022f520a6c00119d505060008a8682770004571412580022b52088c00115dd04360008aea8217000456f40fd8d1211d42af879481db008c00d80ec815b00d405640eb8002345a053c29f014d02be0008d18814b000468e407b80aa01ec046c00119e501ee5a6847f1f3a2d2443e810d0222011c17c8e39190a36c46a693c30ca5015671a8c271d12015404680a500c611fc7c484510c9e0ab415d80af167a2cec03d8c7d007e0254369872d05920b2c12f8087024a36a41f18e18815f018c23f804b1f12193c22885bd015e009c93f87bd0daa17ec5658acd02221e0a057c2ad08a2325c5b48b671dba41ec12f86d3010e1cb409282cb1b820f8c738404b88a2012c8ce85ad0105029600085bd19d2311483d86d30aaa42bc93f8579233a3412046c001011a33a422891a31fd633fc0578681014a3f0404389af042a0fca057c00107ba347a052c00119fe1a042d68fc11dc627442c18d04811b011c03183b308fe3e2422891bd2346193c13e810d04ba020c3408a630bca2d64836836480f72cf443e8dfc80f3000468a402f84f600ba02acc27052646f470a4029811a0e22000c029000238d4014800102aa3a2c02a8161184d0156014800100aa070c72640558002072c0aa80291d160adc23c80551d0e02bc14e84091f7a062c73b8725036606dc75a8d931e4e441440f8c26800300a400080a501fa38ec09d815505320154748847d015e13ac1c485bb0ace2e3403c81a7034206540d58d650282010424484351fde054203cc15505320154748847d09d60e242dd8b91171a088c7e98663093a01e418a8e6680f3160c96090da80ab055423b80eb021601540a780af033205cc0d39107049a0a4c7a586d90db61c4c3ad86c3029a04ec1338079006e01ec03a84231ccd05360a681738216053c0aa80291d1605863bd8e0a829f00a40b98e34821703ac014810b1c6a02bc0d38feb181d042e08580eb08ee00a40578199029e309c7458dcd237a3fac0e08293034a062c726414f9f1a0534616410b81d602bc0aa80290332042c7f590d7034e069473b8e8b1b9a1024726410b815e03ac2968155005202946138c21185a07340a7877f0c5104060f6821a81d7040471d81c5038203ac0b081bf015e06f42968155014a07541f983df0216063c1038feb181a100c60d41d5838a06fc05781ab003e02bc7f580eb037a07541038c2c83ab05547108c411b42160c1338236838b05846e9410b838205840df80af037a14b40528e5502de063c0e28feb188103ae0df80290002029407e80ea820305340df40eb82c206fc057852d014a07548de8feb103e46e422891f102ae078c07581011b8a38b43f6810b1ce904060b081bf015e04b474c8dd3020238ea0eac161037a30b474c8dd3040e38ea0b0c1bf015e3bc40b08e67027605840ea81dd037d07d62c1856d1f3a27dc7fc8661261d07760aa8e3b0ed23b2473e416183da05820eac1bf015e3fb40f681cd80520004052821b185906fe0df81cb80520004052821b1d1507160e081191f7e48c20dfc0291d1605540148e3527d60adc36f872d1f7a39340df877b027506fe0e180af037a00a460882b7037e1e320e1d1a3015d062e1ed818a837f02fc31d40af8052000405280af194906f60148d5f029a35920c7c19503c625320c5c2b723dd05ce0148001014a03f471d416180520004052821a82ab00a400080a51d1203f474a414d8052000405280fc8283374c6168e531aca36643e98e3a827700a400080a51c1603f470841338a9643247cc40ad8232036a04dc30521a1023616a80d90a9901f60f684ff0d020fcc1ef8fd705ad00ae3e58fea805300ac046802900fa38ec0f684ff013636640c680c51d2a4e9c82e8e5304a20f6c32e8673135e0f04748409b811a3a54046802b1c761e2474c407d8056026c0468c2d00aa359408c8e1100523a5471d8267048e1b0435f807d0dee1c4c3ad8eb5249a42447338d99009e14043fd409b805202347f5809b015a38ec7298d651c2200ac27f81ed035e3a5432e87ff1d22399c40a86f8815b064c6cc409b8052207c046802b09c635942b28e7c811b11e404684e3005606dc0af85b9013602b41028e96815b00ac046809b1c710236099813b1c72379c0148695011a13dc23e85bd005600a41af8177028202b43108fab029902b6339835f05f2389c3ff85211a9a))) (q (q (ReplayFast.packedGroup 6 0x4a9c6044101829e033c5df85bb1dde055c51e87b91da603ec2ac810104d64532080c5bb020230a40038c030ac230ba080c7b91da61ecc0a78fe92556300c9198bf881f7053c33984d10a1a2fe426e81cd1851033e06780e9807a3022067c17f0ce60a74058c5bb1eb1017e0a7846b0162017c0a592650521017e02f80b1983630ac1568c2d274a1ecc3bc80b1019e30a406f8c2e8163306c615814f185a4e943dc8ed30f661de42de82ad08fe02c412180e918524f4c7f48591180610cc0e48c2325562fe2074cc1b185630b49d287b91da6136c23580070df2300c1458fc5185d033e615814f181e30b4156846b08ce309c0038c03019e306c38d93a4819f053c607846b08ce309c0038c031856033c5df92fb185d033e6078c2d18560a040e193a7181213bc013405f829e11fc05c40078aa202342a880e9000e088405780e900be15440e5835d0aa208540808551094e033c05240e98aa20b7407d855100be072c2a880e9033208840ea8f350da615542a88203023742cc11840fb8aa203a40cc822103aa0a7c080816909c6023c02f81cb007e0264365814f0aa21fdc12990e3040503a62a880af0202138c02f855103da14b407481c5017e071c1108f35053e05143e686cf07721b9c0e584a722b2046c06780fb0e0e158a0e3c5510022080a0e2c551042903a62a880e9029d03ee07d81c6831f00fc33a417989d611f47b68fd309224332086c29f264e3d82080c249021a040400c81d5021a15ac23e84eb0052154440681790fba068c10b818f0389085e0d181570aa200fc6f080990da61554052932503c507562a880ae831f08740c181d482031544080410d88fa13ac1c485bb0ad600a42a88207031e04344068179042e08840d087dc82f315ac23e84eb005218847b68315034605e412384d50f9e0c4c34842178aa2085c0f782a103461f72124c55100f1091e54c87028483375408c8d66844f112c77185ad044d08de2bc919a844f04bc9c3416f886e4ac2027c6271dde013c00c856f02de11ac140831f035d05be1c4827309ea3fda0afc47f08d6119406c8556820f01bc3f591810c9e043c083415d844a05745f0817102de2fec8e88bf282bb08940af815902ba184c8e88be4844b4a8c5db8159176904de09b8fe2843710d40d3419b87d611fc0cd8f2b05de089c07880ed1dc202dc52792c683d311fc7ce41c3838611fc05a801b2341078652090c914e1073623f81db14821be414380b880bb1a440f0805c834f272c24389b6831b11fc9ec418789ba438c01640d388fe034c052414d8896072a06ec437209d034e23e855b08fe03aa02ec3d10171010602a8c32802316f406a80110462023414c80dd00ba00dc133882d029a42bc06987b30f6e1ee43de87790d861c54769872f1eae001412482cf001608ac1f083d700ea04640ff8117008209b4398813b0e7905362bc85831dc6072a02ec05d029d034e1338037053243a485740418a22142c90784530e62176439e40178082099c08c90df0159004600b8011009e28b411440118452005c0c380a10526001c0cc80d500ba0534153818b065e0874159826701a6160c1fd847509ba00420a6c1cb000e03540a6869501aa129c01382ea829b129c0be87ff04a20a540a640178462069c0cc821501aa005c0c681a7034a1ffc0e541a7802e08b20d2d3a91c45063600b827b045a06347368e22831b03540b5867309c6131c14981e8802f03540c681a5034e0a6400b8673039a086c271816b03d208940cc821c843735c40cc82ae839b03540c681a5034e005c9d287b70e2a1b9c02e821b051a09c402782670a01005e14c805d04960754133804f089614642bc80170399086e06a816509c60a6433981cb03d3112c4cb41a784ca090411b816b09c6112c1ba41a581aa06941148199042906962538027046106369d4822881ab035411840dd886a0d1a06ac0d500ba024410d8079029e02340e5804f08964f2c37d9263042a078c24e80dc81ab024410d807900ba053c04685830b7a009c14c826724fe127406987b70f7a002c36187150e5e091c00282cf0226035417183e307be294415c405d831a07a42268ee30af246f414990af0f723b4c02e8228831b46f414980710b7a069c02a818d060a072c8078214831b01c40d380551fd6435c0d2818d0396094c0f182dd011a0fec23892be860b08c42c181ca834f3fac86b809109fe069c0ca821b08a24664130c5bd0396094c10a80eb05ba0fec238928483d33fac038844d1dc615e40f48055279606ac1188215014a1bf40f141e9889a07a47758087089a16b477141e9a34646f4149844d1dc615e404690af0f6e1c543739263093a3fac0ab830502aa39540f482b880bb3fac0ab91bd0526024473691cb275a086c02e8673132e138c26e8260868f112c1a3432f865e05821a3c1cb256208c2197c199045d07362de8237039a0a6451691cb215e0a6c3ab8e4e865b0e7c527432b8a4a0e642914015853a19b41ee92bb2649003e00a800f0f45004600893d0863f0e247d585c70b1e16ac2b44311899e49ca182c7a526350c0614f936a81674ddc27883531ed23ea44df80b3102d0bfe0b68790852b13742a440dd85ca05bc020829504ce046417f80dd048a1ba400586c500e90bfe08c87170e321ba436393610012091a0a1c01508b2050a000c00108d9) (ReplayFast.packedGroup 6 0x8605f8c210042018434280b3011230b405f8c210042018434280b3031e30ac34280b307f6025c2de80cf1c9e3a4c0b38640819f16f4045856d01d211d48898157033a3d645f38211102102ce04b801517862f045dd8bbd176e023c27480b30cda2f1a030c021017e11fc04b8015180601842ac818d07be0fcc08080cf17862eec5e28bc7177a202434486aa819f0404610818f019e307c61e8c17188215dc3438bf90b76205a067c121182a388c0678e3c82430f7c0748ecf208e1b4c2aa8121187e1a244d84121a15e3ddc20689a28203025c00a8bc1186e393c61c8e93031e033e2de868680c3018407485230cc614940ab80cf185a303c0538c2a81670fec00a8bc3178a202496c4061980613c45fc8021017e30840808c0f00c2300c5fc801502822efa030c097002a2f046098e4f1d2630e40ad866d014d0086010856d1806018405f8c2101d2025c059924102ba2fe409081291851048604b813d187102ce6168663004215b46018061012e00540598bc1186e304c5f5816d014d02ce33d80210a3e15b403080bf184204845fc91e501962a840594121980604e40ae81288043018405f8c2108fe03a400a812102a2008429591090a4a198c33d881709da058c0bb817f18062fe4112812882ff07a400c85ab0ea618020bbc47f01d2442440b8015187a305c5f78bfd178a11fc0749109102e074c29284ed0a56025c14f936b1eaa300c0d98f1713d2087a0b1c0150c36025c5e08c3718262fac0e9829f1eb216f461c4151812e30a40cb81a318062fe40ab80bf18420184094813d802a30f45e28c1706022fba094cc0307f600540948bc312322ed2094c4e9180606ec09485bd0faa2fb2094c3fb25b647d2090c061017e30841fd80e9012e00545428ab3156e2abc5488a89011616f423a829f222608440cb8a8a80c311fc07481a9004204f42b692df2212149400c8aa109da19ec6418a9714a204a40908060827b054406740619f9e04f41c6806082a302fc6108c0324da2fe404b8c0f185205062bb8c2e820300540808bc2827b13b46418fcf1a5102fe9e58be7017e00546159303177d02fe615847f01d202fc3428817180616ec067816d027a1f4205fc0cf01160c9436986cb0aaa05443bf8163028202fa0b1c0e917fa438c857823717ed05460748097187242bc09ec5790896105205fc0fb0b7602fc759808b08fe03a4812813d03664b9c601856d1efe106a0a0c0bf064a1b2c75986d30aaa022c26d813d25ce300c22581e8827b03a404b8c3921c642bc11b8c2481d3033c607849d02c63084615829f22d6053c0b181411856033c0c780e90116303c8cb86cb027a2f9c54e8aa1185a12e425890e309b6054209ec097185230b407480cf086a07a4601816d02c6063c6078c2b232e1b4438686d30f261cb4610849d22321bcc14f8141083a4c8434483e30abe497416786ad027a08220b1cc2b02c616f46164163985a30ac0a78c0f019e0a7c0bb80e9095e12d425b814107fa11fc54e8aa117ce08440b1417781d212bc25a84b70282033c0458c0f012e06fc61b8aab155e30e45f5847f053e3ea440b905f064a136c4f641519f5203ea0a0cc2302a2300c22280e90ada033c607809703d20b640df82d70b7a0a7c0a08c21031e0fec2fd8f610d96198c96d925f04e105060678c0f01d207a416c829f05ae16f40a084b7031619a436985550b9e15e436e4151812e30a461680e902a2308423d843f095e12d404b814f23024ecc1df416387962fe20a8c14f019e11d4607849d012e30ac2de829f0bf645ac36986cb086a1f247f0939123022fe42c893b30922134c2ee8307062e17ba074c015177e01040748175267e05fc6018145029e052e254852706a62a520a2c04102ea300c99f81570296165412a81c9004644c2074cc2b181e0a7c61685bd0082022c0a28c21093a03a404c86cb0da23b4c0a884dd2446142c13593af029d054614f85bd1eb219ac04b8c3a828b30b461580cf028a303c24e80270082025c0998c0a828b12746078027028a00545dc804102f62f8a0a5c015044205ec0c54145981e12740138233019e11fc0ab8041081605d499f8c03095209540e482e100da01ac05c8235079217c418d413389ba11d42de808b07f600fc0f287a308be1b543ac80990b96104a080c097182a30dc2bb8c3e812f00545df8c2b2606025c2258c21086a4c0461540979856001c6018097057e05448cc92fb0499025e0998c0f003230ac23380970b761b4c2aa85d10cc642840808c2124fe3022080c56706b1025e0038c031856454c04b8bf902ae04041b441339856001c6018c2f184e4bec6074101800e300c61586690bf647b404b8c210082055c4c78567031643dc0998a7081e7023c07940fb88fe0e22067cbbf002b0054607405f984e017c6154015981230ac0a780fb019e024400a812d229903ee21a80fb0896308207dd2b11859033e0208c2b00be0a04048801480bf017c60d401598422efc6078c2b029e033c6138ee517ce03ec60d8fb917f2058c6048c2d05ca005461740fb819e474461340cf80be306c9d38c0917ce129c0138c2c80bf303c07d8bbf06be053c23f80cf00bd03ee07d878f0aaa303c9d28c2c81f7303c0a7847f01f615648a6843506be040402fc05f071103ee0a784d101f62fe40bb9233180504062dd81011842)) (q (ReplayFast.packedGroup 6 0x76c242855702be43247d940578002001c52093690e9d00d60488007006a0004003915f002a37340ed8dd100021214003852d1b623cd48b586f30da610d421b85550e5a1f246e4806f08623c346e98591055a4e9498d806122b9010e0008007093a015c02192b9236a1b9495b81571b62001c0538dd280af127400380570ace442c63640578002001c95c922918d9010e000915f002a00e424290a11fa6205c3318157016101060038d7100660e1c27180990da61b442aa8ed31ba201044148dd48083001c019838701321b3c3ae8dd11da2369a01ec011000e31b400080410ace006423385c509d61214014817902ae00f400a80390b76001c04c86d30aaa010c33185d11ba1010e00085670032119c2e284eb090a00a40bc8157000e428424e93591ba2160c6d34041800e00d201ec451233100d64028c6c804337ac1764011a3a2003600081df2332159c24284eb088a00a412384d480170a7c11e40018002003400593cb00f1003605782030016072c0068221011a17ec36985550235003603c8ee50001002e05f800d002202bc005802109fe0004114808d039608c42c1803505ba05a4352935905e61b4c24e84350e32019201ac001024e072c02480c5030a494c077849d2316016417d4021853e0232008c00d045202bc0468007053e03ac008824f233a12742bc85ed0149004600380eb011a0a7c00080151ee21b4c36885551da6029481087b11309003604680af25f60292000c00100f202bc10a8021044200f401a800d0022093c8ce849d0af2010497d809b041501060aa8e3d0086081a008c0a5001a008411092fb03820084110800d042a00f401a84a7215900360068010807b015c008403582ae05ec7f582208023000403c80eb006a08540e58203015e129c008822102f604ca009c435002500d601a80ea80770a7c8574035800201e401d803500160d24151803d04420044169403d837a0974005824f093a48fa01dc0350076002c40582528077000403c403587fa000403c8203042a02bc008822101161e8c2a140138ab2034c2444001807608a401e820300ce085403d8221002a00d4020844b000202cc0758231015e004c0f182210076005400082030b7a025c16e8197212501ee27f80c080cf13fc10a816d0182088201ec041233a15e42268203007613fc01e822901820884057823100f605b4021c29723c500f6020919d0af2113410184ff045e01ec15b8299002216f4110803d0f76465a01dc03b0082094c88e80410076094c25a84af08f600641df403b84060ff40f680b309fe019c10a808d01d608c414b80af09fe07b4033803b0ada16f41088f610c860b72020c1cb011a010c04980bf015e08a4067820308a215b44fb9251007e16f402086631eb2055c0fa8230808315b401f808b0166497c98781570346026402086cb21c603ac27482dc819f02cc00a820301d615b401f85bd1ec2198c92f8f350d96022c1fd847525b61cfc15784db261e068c14d818305b502fe010822081270a4c04980bf04423224161829902c102fe049829f052e05ca049c293045a0b446448221054a0942021c215039607b405980bf025e080c00a8119008613fc07580c1044205b43c08253012611ec3658eb321960b7405780a509f2060c34481e3032e278a060c0d5015d02fe05980bf0442435c8dc820304c202ba05fc4ff0166072c228807b00e20fec045816d22661b4c36585550e5a1e4c09d810b040602bc07585bd027e42cc14f80a708ea1cfc3e8860d09ca15ec3b98721014a0f8c92e855f0d120b3c50086ac80f701c403d820a8167159c23e826f00ad025e7f0903080bf16f40864057811a005410180af0022088401985bd053e3d8433180570ace13ac8cc843524ea053202bc0790017002c118400d800e08a2005c203015e008411085351c7a003410180af0b7a008411080150066022c79a829f1ebe3d8436986cb0d9e19c4333866b0aaa1cb438c86c30dce173c05980bf21663d5c8f082670afa0b2415a811100ae09140058f6b00ea0c9c02f8089012e1cf43cc876b09be030202fcf350da61cb48f082670d9e1b0c0198075064e3dac14f82c9056a16f42aa85cf0afa1c648598f610cd6199c33886cb1ebe022c1f3805f0eaa137c3b780c1a1c610e202bc033063a015c0ba80890e7a025c39887992422128406080ac80af0c741f387550ea21cd4908805705aa001c09240578e22015c08a40bf815e080c0108221053e16f400a80331ec219ac0aa40618b7a47ac16580610bb61d4489140618f561fc403040b38562098c164409787c21ac4044c11723bd01862de83b705960b2423892f4801b02bc101808d004208842de80151e6a022c23a86d503ca072c0578203011a0084110829f0b7a005479a86d30aaa173c2bc808b0d9642ac1ff800d080211d43e485d90d9e1b0c38c872d00663d8433586670ce23d7c2258415093a1954118805f80663d5c8f082670d7a01d41648751064e0ad41f3404183ba09740c181b68043080c00880ae802b053c00a8bbf008200846134041808230240308c2b00be063c98180990da6155461090b318590186615805f031e4c0c04c86cb18420fec045809718261e8c616405f9856303c0208c2d053e03a42258415082e15e401890b1215d0106010804100be0d7c0ba933f028a052c601405f80be) (ReplayFast.packedGroup 6 0x4bec7094005806e013c0528051005a07b402580150af201dc4e3800517122e1409187a100d20e3c24e80af1d1d0016016804b002a01442bc804f014a00dc4e38119052e00cc88086d30aaa002c002845d09b6138c26e85d3028a063c3398e531de63662002c037009e029414b80510af2012c00a8267005a271c08c803322021b4476986d30e5a05d4002818f00d2127428581ff059d063e0328d608003149c000418d831a0002083c1070001017602e800081f703ec000418b833600020c3c1e900010616233800082ff135c000417b8716000207bc0f7000105e6254800082ef178c000417394de00020b3c2550001058e7e1800082c31a14000415fa38e0002082c105000105769c8800082ab4d1400041518c9e00020a7d1b1000105360ef800082974cdc0004145a66600020a1d181000105067a68000827f0764000413d9e1a000209dcdd7000104de7dc80008267485c000412da4660002095d14d000104a68948000824b46bc00041218f2e000208ec7eb0001046e3a78000822f3e0400040b7816e000205dc0bb000101b60368000822b0aec0004111857a0002031c063000102e605c8000816b02d4000410d9d560002085c1c9000104060e7800081ff074400040898906000203bc47f000101be0378000800b00dc02780a5052e01442bc804b002a099c756822b005a271c08c811d006644043698719000a490c36786c301121b44769872d0caa3fa424e826d00d21cc48f08b03061d013e01b80a5009e0144016804b002a15e403b826719460a6494d8ca680ef013c63d4037809e01dc63d8077009e00dc9e58c9e806f03fc03b802d014a012c00a8267053201442bc804f095600dc8528ca6806f00dc39387290e26489a07fc077009e328a03bc07701fe4f2c74440ff80ee383c0258051005a07b40958015006602942bc8267052e3dc436992990d9d03ce0b692e880ef012c00a80510af202940058077014a012c00a80510af2002c01681ed0f3e271c70840a59c7a38e407980a5009e014401685791bda322c72182a502ea1fd2079c001014a38e45a4804f00a216342c5857908fe37b46458b53054a446c7ef86d3071215542dd85ce814b38e40278c850b7a112c0288579009e02940798f53005a03fc36985552782173a07fd11b1ea23502079cc871c820e0c6f440a580a200b402580150af2029401991010da615549888e38814b013c6424079923e2684039895c809f000401681ed098e3bbc22580510b3a006423f914d0b1a498c052851d238e162c2b782a90c4201841a5804f01e627045ba402d800211fc03c802d08964534080926281e71c2c52e8e96817f14bc3ce402d800211fc03c8007089613e402881e90096005401685ad0b3a4e4464d8ca11946321463d8ca7194a327c133868910e2061a03cc04b002a00b46368001089645342ac80510af2498c0968eef093a055c6e88dd31baa37342de866b00f1029628d83c280970004031804a80b302fc53c402d8002022c02c83fd089602946d88e39000e07a471b8e3d1c6a38ec3d1802c814b0004028844b0af211fc2d680a5000e07a427c80c91c1e3a5474b8e8f04ce259a064c29f1e6a002c3698e9922223a2a052c0c91ba101660008051089615e42ce93911c5e39f40058e7a80af366c6ea8e8d067e329a028c001233a005423f80f30896146477184150036014405a8eab093203fc05280072332016402b812f0bd21bc448880d504b624d449c842112790296000847f01e6112c20a832d0a32006c755801900a20074771810b0ade14742898389014a0a1c18c81530bc5042e0008eab08fe02d42b682550426083c09b8389050e09fc1d480210e7624ba080c0011dde147426380072466066410781370cbe02e2079c00108964532072c00109f2039402e40ef852e255a075ca35147614bc51b40e9800201b412b8eaa81ab1d0c6e440d3895631b2067c3a924b20eaa064c00b1ba5029e000829f22661b4438686d30e5a155436583fb011611d485780a7027e1cfc2bd858101ee13941ed84428053000423f856709d600a2060ceb3028649c205fc61f0d3e29ca059c0371fe102c61839052815f00cc18840a5896a18fa04dc911124a07f448f40978002075c064407b926a1ebc49640798a223d742e6406b8cde19ac7284067800201ac0eb80b480cb00040338c51039a00ac032919880cf001c69c80652332357c6b18d6725f63532032c5b1088a01946af80010896355c1fd84451ab6001c69c848703c2359c6b28d631a5e16f423880f280cb00040ef848509d6159c01480e500ba359c794837306560032015c00100ca1214015809d01423bbc00d82a9097e46c405b868104fe24ec2a080fa80570004003802b002a01942428157035e0a04154809f003646c405b81b3055a01ec03c806707c60814387872d059a099c0468e051bf643146a3406580ca024e02a8e8a80cb02340038071012637346af8e0b025e04644908e3500ca4c8c7304093886a112c6e68d5f1cee3a247058ffb1cc102360008445268901ee7468d671c263a5c6cd92dd1cd101e66e68dd11b4e37546e98dbf0c3a01e43174057800e015c0d640798f661edc759875d21b6355c730902d1b11019e0008e351a9a389c17c81f7039a3602032c01504ce089a030c1cd0001000e00187cd1a79016600084f701f6)))) (q (q (q (ReplayFast.packedGroup 6 0x14480a8e110126016479a86d30aaa00ec0c38435053e45ac24e86cb0116001c01c856d07f616f402f92b309b6198c39f92df08ea393c9b88e928127001c02280930076001c03b876902fd024e02c809300a200ec2b6800701323b3c155897112f602a44b940998076045404980510ada061c0038019000a1da42d88121129e0634080837317121ada049c1ed00b200ec2b68187000e01dc08b8ee503423dcc644810100360aa4022810d1ca209f413f80fb09da11142da85b100a613646b18e0f04ce0b94021405385ea0cd428240439442287c5128a1b14521a7405f40138dea004c8a0403b808600ec00380770126014c03180b502ce06cc7478e891ac6365c2ad914080a7010c049809900763a246b1800700a6156c747405380ee014c05a8167036645046cb405380de014c21b8e7a80a7014c00d8059208a415c96a876100a21d2c09686c906fa361204cc03b1c1d024e01d8e96808700ec0038019000a01dc0cc8051022a010c7478e391d122e247078141052e051472892791d2d00ee04983fb034600ec0b28051013206640968299275206dc2de8027215e403c54087b325b6063a0dbcd650ffe394a0b2c5830133068c0038e0d18f613740cc812d0ff2351c6bd93a91c2205942a48df28077024c0d1803f0076059c03780631e6a1b3c3ae80990b06381459c901100021fe204cc16700c63cd4369855500de0a7c049906b20423af201dc093034600ec0b480990b0635ea04cc09302d20fec14f808b000e365426e804b1b3100ee04981a3053e00fc04c86d30aaa06dc01d90211d3106de01f809303460a7c04c86cb01160fec2c180071c1a1e8c70841a3800a01dc02c8063016a059c6c082f90366407c6a681990346014421a93c302d20bca049c093036e01440968059000e382c7438e8b1b2611d494941b7836e1efc70541b7812610dc0db82ad025239da0dbc093086e016479a86d30f92001c74384351cee05742c893d31d15068e0248127002904461648f6b055a014c08640ff8486058a021c11101fe02e2020c5bd0d1211d404784e90e8214f43e481b30346037a01ac051006a001c01e8dcc806b001c02c860709fe010401a8007008637420d8c99501a2248a08ac06d022a04320d2c05912ba247c133877c83470ab405c419d868604d20cdc333010106360078caf1ce63a148288e1e83170aac010892e81670cec09a405198f6328c0288005192a01dc6428ac7159202cc0aa81610b3e009c65240b3994a32141338ca30532001464a8583215e16f43de80b30e5e326c8208128831301dc03180b681fb018c024802f016d01460288005192a32140958435194632949588c7a81a7055409540518ace3284653856d18da01dc652818d00a2314407e8c61102e16ec6528ca70d120624069807112550626652807700c602dc15687670f821ed40028c95190a4a746514051994e159c6508ca50d1206342ac8005192a01dc5638ac900a2326c0bd818382aa05820bdc437034d05860318049016a02dc097c08313d60052028c21b00a1013e243804e80e301c4097408180e209e200ac0810029020e041801480ff01fc00a4087810e00520acc277002905562288014824f049c00a4047808e0052024c0490029018e0318014828b0c240c541219036003a083c17b036101468cc805081df03bc02c40c58fde3742011c0c50045017602e84f881cb05647d040898112041a06ec66500d1036e18580688103018c040408380c6020a03fc06300fd036623e80d8819b00145b240c3800a399a057c33907e9016e33b8dbe80b3003c02c844502b9016602c800f0b8e04a49dd8e3d088a05542ce8069081638ec17c81891c6d0166007811d00de01dc2178243278d011603b84f88047008c0618176801f016c00793a7033202bc06d80590ab2011202cc069086e38ba022c05b001e4e9c026809f015e066406d804509b603ec1418e2300ee0fcc2b7868100ba033471e84870e0a016202ec0d900b9036e03b812b0d0216c471e83f301ca0dc2022c05b001e013404f82931dd2055c9d380af00d200e4034840b0e0a011417c8410808b01a47218e41008a37a2066d05906c9016e02d8c84815f016c0078ee519090296344812080b738bc034843700b601a2007c00f1a99016e71c87bf1bcd003e007805b1c5e029406680691c7e001c6d987810056321a052c05b014a38dc0038db0814b016c0348e2f0f0238dc0088c8480b738bc71e805b08de14b4007807700d20fec6428e350f0236c42b6816102fe13e46c081d31c7638e40c185bd1c4640e40d189e680b7016c0348437001e02946d890850d821bdc8658e35026e3602052c069086e003c71a80690072102c644829305f238e43d38e3a801f01a405280dd001e10dc057400f81ba029403484a7007236bc08c8171206e1e1c3c586e71c62036c0078e3281bb029471784ff019a01a406e90c518d236d4015c061005502960038e371c5e05140968069086e02942eb8e3c828b01a471780dd190902be03490450ebe3b4c9408db0814b03343a3817d034901a60028e2680a301dc0378151023a061c0958143256a041c08784d3207a479454c8fba809f1ea40a1404b88ea4f4201bc1ed009607cc4d380371249012e4a68913006f05cc761402d89d6125a005cf351db24292002c02d009e00dc05280051c1e) (ReplayFast.packedGroup 6 0x1e7a008c0370006004408c802f00b2001403b8021007a048c33b8065031e0fec02e824107c6157c02086891a5e05ec4d881a709e2019c06a83f3072e10d49b78142807b00bc77282ab005e00dc008804f00320c8c022803c809f0454001812b009e066c1c8807b03f201e2027c0ed01e20434289804384fe03ea01ed26d005e006403b84870b6216ac2d19077007a0e741c883370a562e641e9403d805e006403b802101da03c400e831907a500460178011008600840288dd300060164010804f007a3742027c005004236fa01ec0bf0079010e00280770042000c21a81eb025604a4044827f102d004601b802f000601640028077004213fc772809d022a4744091879f1b7e006c09b8011021a02d400e8d71016209fc07c810f011e020417a838909b6369c133802721c2256c4af892d0c2e035c23a84ac806f00bc03b8043073e00dc48d839d0c4a19fa01bc911004200dc1af836f07e6247a01bc043006e244401780211b720e341cb891d123e0ec40278921010a16c4493404f800a0084001843503d604ac8cc804f011102160018059000a008432886a90652377c6e38ddd004e079a021c037005e24a411180770042000c27c892b010a247c02183f2810b008434d8dd4806f00bc001805900ee008427f805306be00dc492856709f224ac021891f07c6026c4948649010a0e1482c891d124e1814535408580ee00dc492856709f224ac04d89290c92000c02c8021005e014c021891f07c20f8c1af891109fe246c11c80d71246144c04280fa8137026c0018059004201dc0178053006e24942b384f91256010c48f83e306be24441ce8ec70a36246c493892301ae262204dc9110006008403b802f00a600dc492856709f224ac021891f03e2244c02c83e106be02c409c809b071a0e7428d891d1236248c8958d2704e9026e03b8037124a159c4888003004200bc02984f91256010c48f81f1122602c440b8005248202141c282ef05e21f0a042c077006e24942b384f91256000c010802f00a6010c14183a680870d7c02c809901520cf41c88397122a249c48d892904ce4cc201bc02100a6244401780770ab207f404d80370c5a02a452c92f7016100be0018059014200bc0218a47122d014e1f983df123d010e01780030042016405080511d9e24bc029804312d20fcc4b5836f1b71010e001802100b202840288ecf125e014c03b83f306d241644b584f912ee25ec34f8dd4805f02840178043125e029404240cb81d20202052c00300a2029402980211b4d029602c826701de03a40cd408580060284017805100b2010c497835f12d2029413380ef01d202041a0808512ed029601080a1005e010c497805312d2034427f835f06420b9c39c8701030204e439987db0d720144052896b075a19ec065864712ee48244b980e101e247e2065c96b12d201dc01080030196255c1a08977023e48244b889730ace02c40b140cb84be01cc1a285b112d9029603b802101520cf43e3897680a7000c02c8077004207e44b5817301320fd44ab833d0662099c4bb858712d100be01789168087014400192f300b100be1af800300b201dc010802f058a247c0548059058a247c19e8331124e3c3c48d402f8142000c02c87d7122a2444050805100423744001805902da0a5c0ad8d7d003201dc01084f123ca0d4c9368fab0132032c5848762804300b40028e65004237ec001800727523b9403b8c891ee6006c086827f01f603fc13e81a10ada014c022818703da016413385b50b62010c11d8d56804303740288187086a000c02c8f350da61b3c39686c305fa0442001c00302aa061a001c00301a5007605b817704fe0612001c06300ee159c0c480b5003a05dc0848003008e00bc04f40038ace01dc031801d02ee2af405a815126a6029402e818902aa021c2d9800304fe0eec19b400380c601dc0a88567016a00749a980a502ee02c455e8155010e16cc18c8097000601740c483370776147c78c8287074600841ef8800803b02940c48077102e09fc14381551a4a445403b806709e2018c0a880b500ba0072052c003022a06242b38077014a205c13f8287222a349403b8e3d00c602d40d98559019e044c74b8d6700a20a7c17f40cf80ee018c05a8019173204fc0aa8159010d0296749806300ee00140bb8319012e39a40528e990b7a3a5a052c3fb1b36359c9ad8e98812f006403b818280073754031807702a202d402e818902aa037c2dd846b04fe0a1c1428003222a349404b801d814a033c28f8153003a020c00a81592495033e067802107e6267a067c197019d02962d9933d010d000e03b8063016a06cc2b380190ab235c40bb8319076a05840238dcf09d2029400140df82aa01dc03180b502a201742b383bb102e05dc9a98abd010e16cc19b4003800631c203fc04900fd00f601e802d1bb200b46da8ddb256236aa05fc02d06c61b4c2aa86072566198c2de916b093a1b2c1fd92db1ae249046ea81311b7102be081819c815305cc1fa409982e602ba016c03b030e00b40aa40938092049c03f402d8126016401d8187086a001c04c8f7319124ea400d8293021a0ab401692b11c26383406f87c10f6a4c946f9402d807602646448f730036043413f80fb030e16ac0038045012601642b684450b6a00b47488e110b06099c07540998126016401d8187086a)) (q (ReplayFast.packedGroup 6 0x574732817f008605744e08e588043000c03b8011000e008c1448681071a00840188189000617ac13f83f08063000c008802305121a041c68021000a0aa401d8e650bd601dc003866300d20fc42dd85d10f7a1b5479a80508023000c011803100220aa43408037004a00d4030814d055200f419b819d066e016424385b300720f8c03c403d80ee018c01e80b480730014243808903d6000c4da8dd100d619b46dd4035855200d201bc003055201dc2b784f9006b00a401c401180460aac001803100460d7c00880372682010402c803507c601448fd804512660e6c4c94045806201641f18077221e1b4c39682cf23c20b2c12f82ad0f8e02e44d680af0b6201e2021c66b1cc100d600280351b7d010603b8063016a034c01ec5410086062201bc011008a000c2b7800500ee0dcc01c86191e7a416476383a1071a0c1c07880ed02ee3f2c25e4011806e01dc01e801109f100f601b807709f2000c08d86f10006001425f8933126e4ed41f1861c806f000c00284bf006e0e841ce803d0ade14b408d818f0de224c449989431e7a1a7c49f403d8006001401e93b50c3a0f8c1b98933134e3cf40fd891e807b000c00284bf137a268c35089b8806f000c01b856f007300e44d889af0d32269a01cc03913b61a9c4e540398d361a844e440378006004408d86f1128624cc34d89408063008c03b91f102e60fcc0548099143a0e5c19e833b004a00c401b80030ade01fc02c860918d6099c9f18da6806f000c00284bf0ade180c635893b27c618740d88d3a8063000c011802500ee02a419e83f3072e47c408d8a09006200ac37840318006008c8f8807701320fcc1cb80a9067a0cec0128a09023605cc50e8005274e03b4078807f00b218241338031018e189c01b8c6b05be47ec01e4031804647c403b809907e602a419d93a700fe01640b98a1d01da043415683d500620b2c39386cd007100f60018c670ac2312201cc09500a100de03b80b5021a150432f403387e62af40c989fe805f000c0738c9718be05ac646402980061a02011c02512f6008c4b5869b0d421a7c4bc897312ee16cc79e84870051008e012897b004601dc054809906760cf401489770d3a121c4b94029922e255c4b68073010d009603b805c804701dc003802309f225ea011c0030076001c002802512e6008c73586891cdd0096001803b000e001403b802512ee1a7c4b5821302c625144b885391cc50096001803b000e001482c85b30b5225a44ab8975047e37fc3448e028047000c01d8007000a156c73140218216169c09d810b08c602d2008c003000e041a006c0330f35002e1cc83f28007000c0108019001a055c01b803d0072014c02081ab0352065c02891330d9e1b0c373800b1d2e2e646b38d9b004a0a7c847936b088a12747498029004642842668678801700f401b800300a600340ab80410356014489986d10e1a1b3c37386c30da61cb40cb81a906be0f8c008829f0016099c1348263009e046401785771a5d013e01c82c1040203dc6c881b503722dcc5b78d5b01ca1cf4847861721390046029803707c600f4001800d02ae01040d5805122661b4438686cf0dce1b0c0cb81a9007201dc01081230022358c6cb82c10402157c8478e7b03663a3c24e806f01764fbc8ec4041808200340ab803d00a6013c02891330da63a5c2aa8e992166384a020c03d006e000c0068157009e014489986d10e1a1b3c36183df00b60b0410482010abe06cc0208e8f1cf6476409e80d92775010601b803d0006014c0068157009e014489986d10e1a0f7c02d82090abe1b3c36182c10da61cb4767803901ee392c0208e7880b7000c029804f00a23b3c01b8071001601cc133805b0ab201947068053009e0144001803d007213ac02f8e1080e300dc0068003007a014c0ab804f00a244cc369872d07be4784707405b800600dc0328053009e0144767802107e60f7c02d8e8f0ace0aac529406580a6013c0288ecf00420fcc01e8037001a000c2bb855f00b6048c0c88d9680b7002c039805a809f00841f9803707be000c03b8ee5009e0904017805d13621a243cf405b87be3f644d3405380b2000a01ec037001a00140108003007a325477281ab00e2016c029404f806e00840018ee500e2014a01ec0051cca000c019803700d20034002829f1e6a1b2c3678eb30dce00f40d481971b12355c865908f1cc612740c290a10b76198c7b040418d0e16ec0c2403d80d2000c79a86d30aaa001472280c326e239a201bc005004236fc0028021000600dc01e843503d60224095403d804237440108dd30006016401092b11b4d00de03b88170b760084006819500a206440cb8dd11a7236e40f78dd4805f04640c7402584820b0473f40238b2e057200ec0051b7d00466b18dd101e63a5a006c021000600440388077005e00340118105026a0cd41848019003a205c6928469050e03d400d80b6803b0084001801100e201dc017800d004600740828135061200640bb801b004a4dd4147846901f500be00e80110006008403b8105026a0cd41818071016600641d183ad064649b4011817726a6006c05c9375050e00da00ec02f0022000c0108077020a04d419a8303016601c400c832324da00749a98023003602e49ba827f258e00de28b8388805f0044001802100e23b941554011806e004401e80030042) (ReplayFast.packedGroup 5 0xa2015c003000232ac62a8e9325021e2c3ae8c81249a32ba00bc0030002002401783fb006238f41ef801718aa35ac01582a91d26352c6b684dd0532160c6b788030095005e0018009002e00ac0284017800200c471e800902320f7c03b81ed00a20aa404f801f022a006c0bb8307020a020448b82c5270d0026000803100663a4c048800900c6053c0a581b3031e000c00081ed00ad0026000802f006238f40198035229e1b3c37386c302ea00fc1eb83db07c2063c2538119001202b416290de8013000471e914f0d9e1b9c3618175007e46cc2538f250232005c0568259001202f430a807505d2098c3988b970e7900d600180011d1900ce0018001005e00c471e80331d3635ac5ce8ba102da3a7402a85bd02321e040538e80806700048678d66805f000401740318026000c000803b005f0014734402980a2009602391a0804700046ef402180023772009c0011ba900460018047013a06bc0318077016a0624023809f013a09fc0a483888017000c04f804d0055000600180010016004414980770042027c050801b008e013405a8059005600cc0098193028e031426283df135e01ac1b58df48027000c000800b00220a4c01080a100ee027c00d80b5009a00ac019810d035e02c4009830d074a0a1c1aa80fb24ae13f2009c00300420004149809f009a00ac03b801b016a002c00880a10066009419b40118006001401d93b90006001401d80692752036c2628e008017000c00880010526001403b81150042027c050801b008e01340058681016a054402c802b003e06cc9a980b10102008c6b88dd1053236946d480131a69008e02c83e303490086028800127864bc471c40118006000401d801100a201a40008005052e37ea008c2930142067c014400d8152026419d80868003000c01180050022001c01d802100020e5410c80291cc639840558e448003008400880230002000c03b8173007601a40038005055204cc04e83ef14ca13e41098047067a00a46fd826714fa28e2000c003000a000425f8021002200ec066800d0b3e24dc001803b000a313c64b801900ee27140be816700ce323403686b6801b000c00280110076398400180050022001c01d80011cc6355c26e855b1dae19ac732400180060084011807702e62874008803b000a066401891a7001a00041c08179005e18dc31c8b69158a2c440b48602805f0fac03b8173003204540a040018332028c000802f03150036001819900ee05cc1ea803b00d2055c1ca820d14ca02e404982ad001a0142018c1730432084c17b80ed016900860108011000e01dc27c833700220084001800700ee00ec00285b10b42))) (q (q (ReplayFast.packedGroup 4 0x14000800f20a200f2002c001001e00a4002804100663b240264005800a07b4000800f002e00a403e82a9003e4e9c005809f003601ac1838067157a032c0044005805e00040078029005a013c021816f0045000602c804b002600140038000800b11140a1808d007e04a4038812b01f6049413f80a08003012c0378029002e000400e802d02ce04740618033000a01540d985bd08ea1b2c0b480c0803b005c0148051003a008c0458f3507f6196a025c1ed007f111404680610255005e00b807300520164025803f088a099c2c1815f02ba16944b040738052005c21b841d001e405401f400d80ee003200cc019025d01c603b80fe801300240d2406d80ee03f2000c0011d250016002881c80d701dc0bb4069800238f2033c0770209000e00181ac80cb00046394061800615ba02fc00300022e8a02ec0011a7d016e0008c5480af00241004055800200146c7405380120b1a027c0011b9501360008c9c809700040018e80808b000473f4043800236b2020c001190100fe00180011c3100f60008e12807700045964039801224ca01bc077016900ce0028001193100c60008ad28053000474b40098002002401883df274e00a46538e130002000c0028e691c7a025c74b8583019100a60008b98802f000c0028e60801300c41ef8009002e) (ReplayFast.packedGroup 2 0x9c0104009801e005c0ba8f0900ad001e00380090002002c007802f005a01a400c8083002a00ec018805f04be044c14b817500a61cac02b4011800200940238011013a027c00a80e300d9005e823802e802700040aa400f83660022005c2ad000d00260028036800f00040c4400580c600060178001008a)) (q (ReplayFast.packedGroup 1 0x24032805b005605c40a58003007100260008007009200d403482970012044c043825f001601a476d8016801301a414b802f005a0024011805d094e) (ReplayFast.packedGroup 0 0x1e8001000a00d4017802d0026003400880070092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26346 : (runProg 6 (evenMask 217) (s26346,get4 s26346 0) p26346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h82 h85 h102 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3988 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z798 u8 8),Z5177,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6782,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2945 121),(R (R Z7528 u82 82) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z189 u72 72),Z4364,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1073 85),Z5862,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1995 101),(R (R Z6958 u82 82) u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7786 u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4684,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),(R (R Z6206 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z7126 u119 119),Z2341,Z2341⟩,Z3456⟩,⟨⟨Z694,(R (R Z4815 u8 8) u72 72),Z694,Z694⟩,⟨Z1528,(R (R Z6632 u44 44) u108 108),Z1528,Z1528⟩,⟨Z2558,(R (R (R Z7336 u44 44) u88 88) u108 108),Z2558,Z2558⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z826,Z5345,Z826,Z826⟩,⟨Z1773,(R (R Z6841 u44 44) u108 108),Z1773,Z1773⟩,⟨(R u121 Z2977 121),(R (R (R Z7566 u82 82) u119 119) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4444,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1112,(R (R Z6004 u44 44) u108 108),Z1112,Z1112⟩,⟨Z2124,(R (R Z7017 u44 44) u108 108),Z2124,Z2124⟩,Z3274⟩,⟨⟨Z592,(R (R Z4741 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1397 27),(R (R Z6321 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,(R (R Z7170 u118 118) u119 119),Z2374,Z2374⟩,Z3512⟩,⟨⟨Z712,(R (R Z4849 u8 8) u72 72),Z712,Z712⟩,⟨Z1546,(R Z6671 u128 128),Z1546,Z1546⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z7397 u119 119) u128 128),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4164,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z901,Z5417,Z901,Z901⟩,⟨(R u116 Z1847 116),(R (R Z6883 u119 119) u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z3074 u52 52),(R (R Z7675 u88 88) u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z4524,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1202,(R Z6054 u88 88),Z1202,Z1202⟩,⟨(R Z2166 u108 108),(R Z7051 u119 119),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3352⟩,⟨⟨Z639,(R (R Z4766 u8 8) u72 72),Z639,Z639⟩,⟨(R u91 Z1429 91),(R (R Z6394 u82 82) u119 119),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,(R (R Z7203 u82 82) u88 88),Z2412,Z2412⟩,Z3575⟩,⟨⟨Z733,(R (R Z4881 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1580 91),Z6726,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2708 37),Z7447,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4276,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,Z5493,Z990,Z990⟩,⟨(R u101 Z1894 101),(R (R Z6925 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z3155,(R (R Z7748 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z485,Z4596,Z485,Z485⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6142 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),(R (R Z7083 u82 82) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3390⟩,⟨⟨Z676,(R (R Z4793 u8 8) u72 72),Z676,Z676⟩,⟨Z1501,(R (R Z6542 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2451,(R (R Z7273 u44 44) u108 108),Z2451,Z2451⟩,Z3639⟩,⟨⟨Z770,Z4910,Z770,Z770⟩,⟨Z1623,Z6748,Z1623,Z1623⟩,⟨(R Z2831 u56 56),(R (R Z7501 u82 82) u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4000 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z803 u8 8),Z5192,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2949 57),(R (R Z7537 u82 82) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z193 u72 72),Z4384,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5964,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R (R Z6979 u88 88) u118 118),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨Z3219,(R (R (R Z7820 u44 44) u108 108) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z550 91),Z4704,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),(R Z6224 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),(R Z7135 u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3469⟩,⟨⟨Z700,(R (R Z4820 u8 8) u72 72),Z700,Z700⟩,⟨Z1533,(R (R (R Z6644 u44 44) u108 108) u118 118),Z1533,Z1533⟩,⟨(R Z2565 u52 52),(R (R Z7355 u44 44) u108 108),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z830,Z5351,Z830,Z830⟩,⟨Z1788,(R (R Z6864 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u121 Z2981 121),(R Z7646 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4463,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1129 85),Z6009,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2137,(R Z7024 u118 118),Z2137,Z2137⟩,Z3283⟩,⟨⟨Z603,(R (R Z4749 u8 8) u72 72),Z603,Z603⟩,⟨(R u27 Z1401 27),(R Z6340 u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2380 u102 102),Z7177,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3547⟩,⟨⟨Z716,(R (R Z4853 u8 8) u72 72),Z716,Z716⟩,⟨Z1550,(R Z6686 u128 128),Z1550,Z1550⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z7405 u82 82),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4188,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5431,Z906,Z906⟩,⟨(R u116 Z1854 116),Z6902,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3106 57),(R Z7696 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4544,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6076 u44 44) u108 108),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2170,Z7057,Z2170,Z2170⟩,Z3359⟩,⟨⟨Z648,(R (R Z4771 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1469 u21 21),(R (R (R Z6466 u44 44) u88 88) u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2421,(R Z7209 u82 82),Z2421,Z2421⟩,Z3595⟩,⟨⟨Z752,(R (R Z4887 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1590 91),Z6731,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2758,(R (R Z7454 u44 44) u108 108),Z2758,Z2758⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4292,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5540,Z1006,Z1006⟩,⟨(R u101 Z1899 101),(R Z6934 u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3170,(R (R (R Z7753 u44 44) u108 108) u128 128),Z3170,Z3170⟩⟩,⟨⟨Z501,Z4616,Z501,Z501⟩,⟨Z1329,(R Z6158 u118 118),Z1329,Z1329⟩,⟨(R u37 Z2291 37),(R Z7089 u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3417⟩,⟨⟨Z680,(R (R Z4800 u8 8) u72 72),Z680,Z680⟩,⟨Z1507,Z6548,Z1507,Z1507⟩,⟨Z2465,(R Z7280 u118 118),Z2465,Z2465⟩,Z3645⟩,⟨⟨Z775,Z5072,Z775,Z775⟩,⟨Z1635,Z6758,Z1635,Z1635⟩,⟨(R u121 Z2932 121),(R (R Z7506 u82 82) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4016 u8 8) u72 72),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z810,Z5221,Z810,Z810⟩,⟨(R Z1735 u38 38),(R Z6823 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7550 u44 44) u82 82) u108 108) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z247,Z4404,Z247,Z247⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5984 u88 88),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),Z6986,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R (R Z7825 u44 44) u108 108) u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z560,(R (R Z4733 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1387 91),Z6256,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R Z7143 u119 119),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3483⟩,⟨⟨Z704,(R (R Z4826 u8 8) u72 72),Z704,Z704⟩,⟨Z1537,(R (R (R Z6648 u44 44) u108 108) u119 119),Z1537,Z1537⟩,⟨Z2594,(R (R Z7363 u44 44) u108 108),Z2594,Z2594⟩,Z3749⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨(R u85 (R u65 Z868 65) 85),Z5371,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1814,(R Z6871 u118 118),Z1814,Z1814⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7657 u88 88) u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z343,Z4476,Z343,Z343⟩,⟨Z1155,(R Z6018 u118 118),Z1155,Z1155⟩,⟨Z2150,Z7037,Z2150,Z2150⟩,Z3319⟩,⟨⟨(R Z614 u108 108),(R (R Z4755 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),(R Z6358 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z7182,Z2389,Z2389⟩,Z3563⟩,⟨⟨Z723,(R (R Z4858 u8 8) u72 72),Z723,Z723⟩,⟨(R u27 Z1554 27),(R (R Z6706 u118 118) u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u120 (R u116 Z2690 116) 120),(R (R (R Z7427 u44 44) u88 88) u108 108),(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z941 27),Z5452,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z6910 u44 44) u108 108),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z3132 121),(R (R (R Z7715 u44 44) u108 108) u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z471,Z4560,Z471,Z471⟩,⟨Z1254,(R Z6094 u119 119),Z1254,Z1254⟩,⟨(R Z2217 u108 108),(R Z7067 u128 128),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3376⟩,⟨⟨(R Z668 u69 69),(R (R Z4777 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1477,(R (R Z6486 u88 88) u119 119),Z1477,Z1477⟩,⟨Z2431,Z7238,Z2431,Z2431⟩,Z3614⟩,⟨⟨Z758,(R (R Z4892 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1597 91),Z6737,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7471 u44 44) u108 108) u118 118),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3835⟩⟩,⟨⟨⟨Z141,Z4309,Z141,Z141⟩,⟨(R Z1014 u52 52),Z5696,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1970 37),(R Z6944 u119 119),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3175,(R Z7758 u128 128),Z3175,Z3175⟩⟩,⟨⟨Z508,Z4640,Z508,Z508⟩,⟨Z1346,(R Z6168 u128 128),Z1346,Z1346⟩,⟨(R u101 Z2311 101),(R Z7108 u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3437⟩,⟨⟨Z684,(R (R Z4805 u8 8) u72 72),Z684,Z684⟩,⟨Z1513,(R (R Z6574 u44 44) u108 108),Z1513,Z1513⟩,⟨(R u57 Z2490 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3656⟩,⟨⟨Z780,Z5102,Z780,Z780⟩,⟨(R Z1655 u128 128),(R Z6763 u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2937 121),(R Z7513 u82 82),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4044 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z819,Z5329,Z819,Z819⟩,⟨(R Z1761 u102 102),Z6829,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2973 121),(R (R Z7556 u82 82) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4428,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1108,Z5994,Z1108,Z1108⟩,⟨(R u121 Z2106 121),(R Z7000 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3267,(R (R (R (R Z7832 u44 44) u108 108) u119 119) u128 128),Z3267,Z3267⟩⟩,⟨⟨Z576,(R (R Z4737 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1392 91),(R Z6292 u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2365,(R (R (R Z7155 u44 44) u108 108) u118 118),Z2365,Z2365⟩,Z3495⟩,⟨⟨Z708,(R (R Z4836 u8 8) u72 72),Z708,Z708⟩,⟨Z1542,(R (R (R Z6652 u44 44) u108 108) u128 128),Z1542,Z1542⟩,⟨(R u116 Z2630 116),(R (R (R Z7381 u44 44) u108 108) u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z5401,Z894,Z894⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z6876 u119 119),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R (R Z7670 u44 44) u88 88) u108 108) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4508,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1167,(R Z6026 u128 128),Z1167,Z1167⟩,⟨Z2162,Z7044,Z2162,Z2162⟩,Z3337⟩,⟨⟨Z618,(R (R Z4760 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1425 91),(R (R (R Z6376 u44 44) u82 82) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R (R Z7195 u44 44) u108 108),Z2401,Z2401⟩,Z3569⟩,⟨⟨Z727,(R (R Z4869 u8 8) u72 72),Z727,Z727⟩,⟨(R u27 Z1565 27),(R Z6717 u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2697 116),(R (R Z7437 u44 44) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4252,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z979 91),Z5463,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),(R Z6918 u82 82),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z3142 121),(R (R Z7734 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z480,Z4580,Z480,Z480⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6126,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,Z7072,Z2222,Z2222⟩,Z3384⟩,⟨⟨Z672,(R (R Z4785 u8 8) u72 72),Z672,Z672⟩,⟨(R u85 Z1487 85),Z6512,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2435,Z7251,Z2435,Z2435⟩,Z3632⟩,⟨⟨Z764,(R (R Z4902 u8 8) u72 72),Z764,Z764⟩,⟨Z1618,Z6743,Z1618,Z1618⟩,⟨(R Z2827 u56 56),(R Z7480 u118 118),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4328,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1036 u82 82) u88 88),Z5788,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u37 Z1974 37),(R Z6949 u82 82),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3194,(R (R Z7777 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z512,Z4664,Z512,Z512⟩,⟨(R Z1357 u82 82),Z6194,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u101 Z2320 101),Z7118,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3445⟩,⟨⟨Z688,(R (R Z4811 u8 8) u72 72),Z688,Z688⟩,⟨Z1524,(R Z6594 u119 119),Z1524,Z1524⟩,⟨Z2541,(R Z7311 u82 82),Z2541,Z2541⟩,Z3668⟩,⟨⟨Z789,Z5165,Z789,Z789⟩,⟨Z1659,(R (R Z6772 u44 44) u108 108),Z1659,Z1659⟩,⟨(R u121 Z2941 121),(R Z7522 u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3989 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z799 u8 8),Z5181,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6786 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2946,(R (R Z7529 u82 82) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R Z190 u72 72),Z4368,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1077 85),Z5954,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1997 101),(R Z6971 u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z3209 u118 118),(R Z7788 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u91 Z544 91),Z4688,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R (R Z6207 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R (R Z7130 u44 44) u108 108),Z2342,Z2342⟩,Z3460⟩,⟨⟨Z695,(R (R Z4816 u8 8) u72 72),Z695,Z695⟩,⟨Z1530,(R (R Z6634 u44 44) u108 108),Z1530,Z1530⟩,⟨Z2560,Z7343,Z2560,Z2560⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z827 u72 72),Z5346,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1775,(R (R Z6849 u44 44) u108 108),Z1775,Z1775⟩,⟨(R u121 Z2978 121),(R (R (R Z7636 u44 44) u88 88) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4448,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1113,Z6005,Z1113,Z1113⟩,⟨Z2126,(R (R (R Z7019 u44 44) u108 108) u118 118),Z2126,Z2126⟩,Z3276⟩,⟨⟨Z593,(R (R Z4742 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1398 27),(R (R Z6323 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2376 u102 102),(R (R Z7172 u119 119) u128 128),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3515⟩,⟨⟨Z713,(R (R Z4850 u8 8) u72 72),Z713,Z713⟩,⟨Z1547,(R Z6672 u128 128),Z1547,Z1547⟩,⟨(R u120 (R u116 Z2679 116) 120),(R Z7400 u82 82),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4168,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,Z5418,Z903,Z903⟩,⟨Z1848,(R (R Z6894 u44 44) u108 108),Z1848,Z1848⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7676 u88 88) u119 119),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4528,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,Z6062,Z1206,Z1206⟩,⟨(R Z2167 u108 108),(R Z7052 u128 128),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3353⟩,⟨⟨Z640,(R (R Z4767 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1430 91),(R (R Z6398 u82 82) u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R Z7205 u82 82),Z2414,Z2414⟩,Z3577⟩,⟨⟨Z739,(R (R Z4882 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1584 91),(R Z6728 u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2714 37),Z7448,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4280,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,Z5506,Z995,Z995⟩,⟨(R u101 Z1895 101),Z6926,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z3158,(R (R Z7749 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z486,Z4600,Z486,Z486⟩,⟨Z1307,(R (R Z6143 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u37 Z2285 37),(R Z7084 u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3412⟩,⟨⟨Z677,(R (R Z4796 u8 8) u72 72),Z677,Z677⟩,⟨Z1503,(R (R Z6543 u44 44) u108 108),Z1503,Z1503⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R (R Z7275 u44 44) u108 108) u118 118),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,Z3641⟩,⟨⟨Z772,Z4920,Z772,Z772⟩,⟨Z1626,(R Z6750 u82 82),Z1626,Z1626⟩,⟨(R u57 Z2929 57),(R (R Z7502 u82 82) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4004 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z804,Z5208,Z804,Z804⟩,⟨Z1712,(R Z6801 u82 82),Z1712,Z1712⟩,⟨(R u57 Z2950 57),(R (R (R Z7546 u44 44) u82 82) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4388,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5968,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u57 Z2067 57),(R (R Z6980 u88 88) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3225,(R (R (R Z7821 u44 44) u108 108) u119 119),Z3225,Z3225⟩⟩,⟨⟨(R u91 Z554 91),Z4724,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R Z6226 u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),(R Z7136 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3470⟩,⟨⟨Z701,(R (R Z4821 u8 8) u72 72),Z701,Z701⟩,⟨Z1534,(R (R (R Z6645 u44 44) u108 108) u119 119),Z1534,Z1534⟩,⟨(R u116 Z2570 116),Z7356,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z833 1),Z5352,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1791,(R (R (R Z6866 u44 44) u108 108) u118 118),Z1791,Z1791⟩,⟨(R u121 Z2982 121),(R (R Z7649 u88 88) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4464,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R (R Z1147 u82 82) u88 88) u118 118),Z6010,(R (R (R Z1147 u82 82) u88 88) u118 118),(R (R (R Z1147 u82 82) u88 88) u118 118)⟩,⟨(R Z2138 u44 44),(R Z7026 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R Z3288 u56 56)⟩,⟨⟨Z605,(R (R Z4750 u8 8) u72 72),Z605,Z605⟩,⟨(R u27 Z1402 27),(R Z6342 u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2381 u102 102),Z7178,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3548⟩,⟨⟨Z717,(R (R Z4854 u8 8) u72 72),Z717,Z717⟩,⟨Z1551,(R Z6688 u128 128),Z1551,Z1551⟩,⟨(R u120 (R u116 Z2685 116) 120),(R Z7406 u82 82),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4204,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z5432,Z908,Z908⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6905 u88 88),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u57 Z3111 57),(R (R Z7698 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4548,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6078,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),Z7058,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3372⟩,⟨⟨Z660,(R (R Z4772 u8 8) u72 72),Z660,Z660⟩,⟨Z1470,(R (R (R Z6467 u44 44) u88 88) u108 108),Z1470,Z1470⟩,⟨Z2427,(R (R Z7214 u82 82) u128 128),Z2427,Z2427⟩,Z3603⟩,⟨⟨Z753,(R (R Z4888 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1591 91),Z6732,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2771,(R Z7460 u128 128),Z2771,Z2771⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4296,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1011 u52 52),Z5606,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1901 101),Z6936,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3172,Z7754,Z3172,Z3172⟩⟩,⟨⟨Z504,Z4620,Z504,Z504⟩,⟨Z1330,(R Z6162 u119 119),Z1330,Z1330⟩,⟨(R u101 Z2304 101),(R Z7090 u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3420⟩,⟨⟨Z681,(R (R Z4802 u8 8) u72 72),Z681,Z681⟩,⟨Z1509,(R Z6562 u119 119),Z1509,Z1509⟩,⟨(R u104 Z2470 104),(R Z7282 u128 128),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3652⟩,⟨⟨Z776,Z5075,Z776,Z776⟩,⟨Z1644,Z6759,Z1644,Z1644⟩,⟨(R u121 Z2933 121),(R (R (R Z7509 u82 82) u88 88) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4024 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z813,Z5261,Z813,Z813⟩,⟨(R Z1737 u38 38),(R Z6824 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7551 u44 44) u82 82) u108 108) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4412,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1095,Z5986,Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R Z6989 u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3260 u128 128),(R (R (R Z7826 u44 44) u108 108) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z565,(R (R Z4734 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1388 91),Z6274,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,(R Z7144 u128 128),Z2356,Z2356⟩,Z3489⟩,⟨⟨Z705,(R (R Z4827 u8 8) u72 72),Z705,Z705⟩,⟨Z1539,(R (R (R Z6649 u44 44) u108 108) u128 128),Z1539,Z1539⟩,⟨(R Z2616 u52 52),(R (R Z7377 u44 44) u108 108),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5372,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1817,(R Z6872 u119 119),Z1817,Z1817⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7658 u88 88) u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z346,Z4480,Z346,Z346⟩,⟨Z1156,(R Z6020 u118 118),Z1156,Z1156⟩,⟨Z2152,(R Z7039 u82 82),Z2152,Z2152⟩,Z3321⟩,⟨⟨(R Z615 u108 108),(R (R Z4757 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1422 91),(R Z6362 u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,(R Z7187 u128 128),Z2392,Z2392⟩,Z3564⟩,⟨⟨Z724,(R (R Z4860 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1558 27),(R (R Z6710 u119 119) u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z7428 u88 88),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,Z3810⟩⟩,⟨⟨⟨Z88,Z4228,Z88,Z88⟩,⟨(R u27 Z945 27),Z5457,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z6911,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z3136 121),(R (R (R Z7716 u44 44) u108 108) u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z472,Z4564,Z472,Z472⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6100 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2219 u108 108),(R Z7068 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3378⟩,⟨⟨(R Z669 u69 69),(R (R Z4782 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1481 85),(R (R Z6488 u88 88) u119 119),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2432,(R (R Z7241 u44 44) u108 108),Z2432,Z2432⟩,Z3615⟩,⟨⟨Z759,(R (R Z4893 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1598 91),Z6738,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2778 u38 38),(R (R (R Z7472 u44 44) u108 108) u119 119),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3839⟩⟩,⟨⟨⟨Z161,Z4312,Z161,Z161⟩,⟨(R Z1015 u52 52),Z5715,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1971 37),(R Z6945 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3178,(R (R Z7767 u118 118) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z509,Z4644,Z509,Z509⟩,⟨Z1352,Z6174,Z1352,Z1352⟩,⟨(R u101 Z2313 101),(R (R (R Z7111 u44 44) u88 88) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3439⟩,⟨⟨Z685,(R (R Z4806 u8 8) u72 72),Z685,Z685⟩,⟨Z1515,(R (R Z6575 u44 44) u108 108),Z1515,Z1515⟩,⟨(R u57 Z2497 57),Z7301,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3661⟩,⟨⟨Z781,Z5116,Z781,Z781⟩,⟨(R (R Z1656 u88 88) u128 128),Z6768,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2938 121),(R (R (R Z7515 u44 44) u82 82) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4048 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,Z5340,Z822,Z822⟩,⟨(R Z1763 u102 102),(R (R Z6832 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2974 121),(R (R Z7558 u82 82) u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z290,Z4432,Z290,Z290⟩,⟨Z1109,(R (R Z6001 u44 44) u108 108),Z1109,Z1109⟩,⟨Z2112,(R (R Z7002 u44 44) u108 108),Z2112,Z2112⟩,⟨Z3268,(R (R Z7841 u118 118) u128 128),Z3268,Z3268⟩⟩,⟨⟨Z577,(R (R Z4738 u8 8) u72 72),Z577,Z577⟩,⟨(R u91 Z1393 91),(R Z6294 u82 82),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,(R (R (R Z7156 u44 44) u108 108) u119 119),Z2367,Z2367⟩,Z3496⟩,⟨⟨Z709,(R (R Z4838 u8 8) u72 72),Z709,Z709⟩,⟨Z1543,(R Z6666 u119 119),Z1543,Z1543⟩,⟨(R Z2646 u119 119),(R (R (R Z7382 u44 44) u108 108) u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z896,Z5407,Z896,Z896⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6877 u128 128),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R (R Z7671 u44 44) u88 88) u108 108) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4512,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),(R Z6028 u128 128),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2163,(R (R Z7046 u44 44) u108 108),Z2163,Z2163⟩,Z3339⟩,⟨⟨Z621,(R (R Z4761 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1426 91),(R Z6378 u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z7196,Z2404,Z2404⟩,Z3570⟩,⟨⟨Z728,(R (R Z4874 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1566 27),(R Z6719 u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2700,Z7438,Z2700,Z2700⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4256,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5475,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),(R Z6920 u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z3143 121),Z7735,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z481,Z4584,Z481,Z481⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6130,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z7073,Z2276,Z2276⟩,Z3385⟩,⟨⟨Z673,(R (R Z4786 u8 8) u72 72),Z673,Z673⟩,⟨(R u85 Z1493 85),(R Z6526 u119 119),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2438,(R (R Z7258 u44 44) u108 108),Z2438,Z2438⟩,Z3633⟩,⟨⟨Z765,(R (R Z4903 u8 8) u72 72),Z765,Z765⟩,⟨Z1620,(R Z6745 u118 118),Z1620,Z1620⟩,⟨(R Z2828 u56 56),(R Z7481 u119 119),(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4344,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1069 85),Z5840,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R Z6952 u44 44) u82 82) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z3203,(R (R (R Z7779 u44 44) u108 108) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z518 27),Z4668,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1358 u82 82),Z6196,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u101 Z2322 101),Z7119,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3446⟩,⟨⟨Z689,(R (R Z4812 u8 8) u72 72),Z689,Z689⟩,⟨Z1525,(R (R Z6629 u44 44) u108 108),Z1525,Z1525⟩,⟨Z2547,(R (R (R Z7313 u44 44) u82 82) u108 108),Z2547,Z2547⟩,Z3670⟩,⟨⟨Z790,Z5171,Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6773,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3992 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z801 u8 8),Z5190,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6792 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2947 57),(R (R (R Z7532 u44 44) u82 82) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z191,Z4372,Z191,Z191⟩,⟨(R u85 Z1081 85),Z5956,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1999 101),(R (R (R Z6975 u44 44) u88 88) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z3210 u118 118) u128 128),(R (R Z7795 u118 118) u128 128),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨(R u91 Z546 91),Z4692,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z6210,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,Z7131,Z2345,Z2345⟩,Z3465⟩,⟨⟨Z698,(R (R Z4818 u8 8) u72 72),Z698,Z698⟩,⟨Z1531,(R (R (R Z6642 u44 44) u108 108) u118 118),Z1531,Z1531⟩,⟨Z2561,(R (R Z7346 u44 44) u108 108),Z2561,Z2561⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z828 u72 72),Z5349,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1786,Z6851,Z1786,Z1786⟩,⟨(R u121 Z2979 121),(R (R Z7640 u88 88) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨Z1114,Z6006,Z1114,Z1114⟩,⟨Z2134,(R (R (R Z7020 u44 44) u108 108) u119 119),Z2134,Z2134⟩,Z3277⟩,⟨⟨Z596,(R (R Z4744 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1399 27),Z6326,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2377 u102 102),Z7173,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3545⟩,⟨⟨Z714,(R (R Z4851 u8 8) u72 72),Z714,Z714⟩,⟨Z1548,(R Z6678 u118 118),Z1548,Z1548⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z7401 u82 82),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4180,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z5423,Z904,Z904⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6895,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7690 u44 44) u108 108),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z4532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1212,Z6064,Z1212,Z1212⟩,⟨Z2168,(R Z7054 u82 82),Z2168,Z2168⟩,Z3355⟩,⟨⟨Z643,(R (R Z4769 u8 8) u72 72),Z643,Z643⟩,⟨Z1446,(R Z6454 u88 88),Z1446,Z1446⟩,⟨Z2415,(R Z7206 u82 82),Z2415,Z2415⟩,Z3589⟩,⟨⟨Z747,(R (R Z4884 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1585 91),(R Z6729 u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7451 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4284,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1000,Z5507,Z1000,Z1000⟩,⟨(R u101 Z1896 101),(R Z6929 u118 118),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z3160,(R (R (R Z7751 u44 44) u108 108) u118 118),Z3160,Z3160⟩⟩,⟨⟨Z497,Z4604,Z497,Z497⟩,⟨Z1324,Z6146,Z1324,Z1324⟩,⟨(R u37 Z2287 37),(R Z7085 u82 82),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3413⟩,⟨⟨Z678,(R (R Z4797 u8 8) u72 72),Z678,Z678⟩,⟨Z1504,(R (R Z6544 u44 44) u108 108),Z1504,Z1504⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R (R Z7276 u44 44) u108 108) u119 119),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,Z3642⟩,⟨⟨Z773,Z5065,Z773,Z773⟩,⟨Z1627,Z6753,Z1627,Z1627⟩,⟨(R u121 Z2930 121),(R (R Z7503 u82 82) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4008 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z806,Z5214,Z806,Z806⟩,⟨Z1726,(R (R Z6804 u82 82) u119 119),Z1726,Z1726⟩,⟨(R u57 Z2951 57),(R (R (R Z7547 u44 44) u82 82) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4396,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5970,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u57 Z2070 57),Z6982,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3234,(R (R (R Z7822 u44 44) u108 108) u128 128),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z555 91),Z4728,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z6234,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),(R (R Z7138 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3472⟩,⟨⟨Z702,(R (R Z4823 u8 8) u72 72),Z702,Z702⟩,⟨Z1535,(R (R (R Z6646 u44 44) u108 108) u119 119),Z1535,Z1535⟩,⟨(R u116 Z2581 116),Z7357,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z840 1),Z5361,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1812,(R (R (R Z6867 u44 44) u108 108) u119 119),Z1812,Z1812⟩,⟨Z2998,(R (R Z7650 u88 88) u119 119),Z2998,Z2998⟩⟩,⟨⟨(R Z324 u8 8),Z4468,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,Z6011,Z1148,Z1148⟩,⟨(R Z2140 u44 44),(R Z7028 u118 118),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z3289 u56 56)⟩,⟨⟨Z608,(R (R Z4752 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1403 27),(R Z6348 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z7179,Z2382,Z2382⟩,Z3550⟩,⟨⟨Z719,(R (R Z4856 u8 8) u72 72),Z719,Z719⟩,⟨Z1552,(R (R Z6702 u118 118) u119 119),Z1552,Z1552⟩,⟨(R u120 (R u116 Z2686 116) 120),(R (R Z7410 u82 82) u128 128),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z5441,Z909,Z909⟩,⟨(R u104 Z1857 104),Z6906,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3112 57),(R (R Z7712 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨(R (R Z1226 u8 8) u56 56),Z6080,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2207,(R (R Z7061 u44 44) u108 108),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R Z665 u69 69),(R (R Z4773 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1472 u21 21),(R (R (R Z6468 u44 44) u88 88) u108 108),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2429,(R (R (R Z7231 u44 44) u88 88) u108 108),Z2429,Z2429⟩,Z3604⟩,⟨⟨Z754,(R (R Z4889 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1592 91),(R Z6734 u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7468 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4304,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1012 u52 52),Z5641,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6939 u44 44) u108 108),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z3173,(R Z7756 u118 118),Z3173,Z3173⟩⟩,⟨⟨Z506,Z4624,Z506,Z506⟩,⟨Z1331,(R Z6166 u128 128),Z1331,Z1331⟩,⟨(R u101 Z2307 101),(R (R Z7092 u82 82) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3432⟩,⟨⟨Z682,(R (R Z4803 u8 8) u72 72),Z682,Z682⟩,⟨Z1510,(R Z6566 u128 128),Z1510,Z1510⟩,⟨(R u104 Z2476 104),(R (R Z7291 u118 118) u128 128),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3653⟩,⟨⟨Z777,Z5076,Z777,Z777⟩,⟨(R Z1653 u88 88),(R Z6761 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2934 121),(R (R (R Z7510 u82 82) u88 88) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4028 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z815,Z5314,Z815,Z815⟩,⟨(R Z1759 u102 102),(R (R Z6826 u88 88) u118 118),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2955 57),(R (R Z7554 u82 82) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4416,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1106,Z5988,Z1106,Z1106⟩,⟨(R u121 Z2100 121),(R (R Z6994 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R (R (R Z7830 u44 44) u108 108) u118 118) u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z567,(R (R Z4735 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1389 91),(R Z6282 u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2358,(R (R Z7152 u44 44) u108 108),Z2358,Z2358⟩,Z3491⟩,⟨⟨Z706,(R (R Z4829 u8 8) u72 72),Z706,Z706⟩,⟨Z1540,(R (R (R Z6650 u44 44) u108 108) u128 128),Z1540,Z1540⟩,⟨(R Z2618 u52 52),(R (R Z7378 u44 44) u108 108),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z885,Z5391,Z885,Z885⟩,⟨Z1818,(R Z6873 u128 128),Z1818,Z1818⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7667 u44 44) u88 88) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4488,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1157,(R Z6022 u119 119),Z1157,Z1157⟩,⟨Z2160,(R Z7041 u88 88),Z2160,Z2160⟩,Z3322⟩,⟨⟨(R Z616 u108 108),(R (R Z4758 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),(R Z6366 u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2395,(R Z7188 u82 82),Z2395,Z2395⟩,Z3566⟩,⟨⟨Z725,(R (R Z4866 u8 8) u72 72),Z725,Z725⟩,⟨(R u27 Z1559 27),Z6714,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u120 (R u116 Z2692 116) 120),(R Z7429 u88 88),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4244,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z954 27),Z5461,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),(R Z6916 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z3137 121),(R (R (R Z7717 u44 44) u108 108) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6111,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2220 u108 108),(R Z7070 u88 88),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3380⟩,⟨⟨(R Z670 u69 69),(R (R Z4783 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1482 85),Z6494,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2433,Z7242,Z2433,Z2433⟩,Z3616⟩,⟨⟨Z760,(R (R Z4896 u8 8) u72 72),Z760,Z760⟩,⟨Z1606,(R (R Z6741 u44 44) u108 108),Z1606,Z1606⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7473 u44 44) u108 108) u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3840⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4316,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1025 116),Z5741,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1972 37),(R (R Z6947 u82 82) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3181,(R (R Z7768 u119 119) u128 128),Z3181,Z3181⟩⟩,⟨⟨Z510,Z4652,Z510,Z510⟩,⟨(R Z1354 u82 82),(R Z6178 u82 82),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u101 Z2316 101),(R (R Z7115 u88 88) u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3441⟩,⟨⟨Z686,(R (R Z4807 u8 8) u72 72),Z686,Z686⟩,⟨Z1516,(R (R Z6576 u44 44) u108 108),Z1516,Z1516⟩,⟨Z2511,(R Z7309 u82 82),Z2511,Z2511⟩,Z3663⟩,⟨⟨Z783,Z5127,Z783,Z783⟩,⟨(R (R Z1657 u88 88) u128 128),Z6769,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u121 Z2939 121),(R Z7516 u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u72 72),Z5341,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1765,Z6833,Z1765,Z1765⟩,⟨(R u121 Z2975 121),(R (R Z7559 u82 82) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4436,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1110,(R (R Z6002 u44 44) u108 108),Z1110,Z1110⟩,⟨Z2117,(R Z7008 u128 128),Z2117,Z2117⟩,⟨Z3270,(R (R Z7842 u119 119) u128 128),Z3270,Z3270⟩⟩,⟨⟨Z582,(R (R Z4739 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1395 27),Z6306,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2368,(R (R (R Z7157 u44 44) u108 108) u128 128),Z2368,Z2368⟩,Z3508⟩,⟨⟨Z710,(R (R Z4843 u8 8) u72 72),Z710,Z710⟩,⟨Z1544,(R Z6669 u128 128),Z1544,Z1544⟩,⟨(R u120 (R u116 Z2674 116) 120),(R Z7387 u128 128),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4156,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5415,Z897,Z897⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z6881 u118 118) u119 119),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R (R Z7672 u44 44) u88 88) u108 108) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4516,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1188 85),Z6030,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2164 u108 108),Z7048,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3341⟩,⟨⟨Z630,(R (R Z4763 u8 8) u72 72),Z630,Z630⟩,⟨(R u91 Z1427 91),(R Z6380 u82 82),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R Z7200 u119 119),Z2406,Z2406⟩,Z3572⟩,⟨⟨Z729,(R (R Z4875 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1570 27),Z6720,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2703 37),(R Z7442 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4264,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z985,Z5481,Z985,Z985⟩,⟨(R u37 Z1885 37),Z6921,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z3144 121),(R Z7738 u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z482,Z4588,Z482,Z482⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6134,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R (R Z7075 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3386⟩,⟨⟨Z674,(R (R Z4788 u8 8) u72 72),Z674,Z674⟩,⟨Z1496,Z6534,Z1496,Z1496⟩,⟨Z2439,Z7259,Z2439,Z2439⟩,Z3635⟩,⟨⟨Z766,Z4907,Z766,Z766⟩,⟨Z1621,(R Z6746 u119 119),Z1621,Z1621⟩,⟨(R Z2829 u56 56),(R (R Z7487 u118 118) u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4348,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1070 85),Z5860,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6953 u82 82),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R (R Z7780 u44 44) u108 108) u119 119),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u27 Z522 27),Z4672,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1364 27),Z6198,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2325,(R (R Z7121 u44 44) u108 108),Z2325,Z2325⟩,Z3447⟩,⟨⟨Z690,(R (R Z4813 u8 8) u72 72),Z690,Z690⟩,⟨Z1526,(R (R Z6630 u44 44) u108 108),Z1526,Z1526⟩,⟨Z2548,(R (R Z7317 u82 82) u118 118),Z2548,Z2548⟩,Z3706⟩,⟨⟨Z793,Z5175,Z793,Z793⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6777 u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2943 121),(R Z7525 u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3995 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z802 u8 8),Z5191,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6796 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2948 57),(R Z7534 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z192 u72 72),Z4380,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1083 85),Z5958,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6976 u88 88),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z3211,(R (R Z7818 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z548 91),Z4700,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),(R Z6222 u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z7132,Z2348,Z2348⟩,Z3467⟩,⟨⟨Z699,(R (R Z4819 u8 8) u72 72),Z699,Z699⟩,⟨Z1532,(R (R (R Z6643 u44 44) u108 108) u118 118),Z1532,Z1532⟩,⟨(R Z2563 u52 52),Z7347,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z829 u72 72),Z5350,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1787,(R (R Z6863 u44 44) u108 108),Z1787,Z1787⟩,⟨(R u121 Z2980 121),(R (R (R Z7645 u44 44) u88 88) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4460,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1115,Z6007,Z1115,Z1115⟩,⟨Z2135,(R (R (R Z7021 u44 44) u108 108) u128 128),Z2135,Z2135⟩,Z3280⟩,⟨⟨Z602,(R (R Z4748 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1400 27),(R Z6338 u118 118),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2379 u102 102),(R Z7176 u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3546⟩,⟨⟨Z715,(R (R Z4852 u8 8) u72 72),Z715,Z715⟩,⟨Z1549,(R Z6682 u119 119),Z1549,Z1549⟩,⟨(R u116 Z2682 116),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4184,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,Z5424,Z905,Z905⟩,⟨(R u104 Z1851 104),Z6901,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7691,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1222 u8 8),(R (R Z6074 u44 44) u108 108),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2169 u108 108),(R Z7056 u88 88),(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z3357⟩,⟨⟨Z647,(R (R Z4770 u8 8) u72 72),Z647,Z647⟩,⟨Z1447,(R (R (R Z6465 u44 44) u88 88) u108 108),Z1447,Z1447⟩,⟨Z2418,(R (R (R Z7208 u44 44) u82 82) u108 108),Z2418,Z2418⟩,Z3593⟩,⟨⟨Z749,(R (R Z4886 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1586 91),(R Z6730 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7452 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4288,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,Z5508,Z1001,Z1001⟩,⟨(R u101 Z1898 101),(R Z6932 u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3166,(R (R (R Z7752 u44 44) u108 108) u119 119),Z3166,Z3166⟩⟩,⟨⟨Z498,Z4612,Z498,Z498⟩,⟨Z1328,Z6151,Z1328,Z1328⟩,⟨(R u37 Z2290 37),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3415⟩,⟨⟨Z679,(R (R Z4798 u8 8) u72 72),Z679,Z679⟩,⟨Z1506,Z6546,Z1506,Z1506⟩,⟨(R u104 Z2463 104),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3644⟩,⟨⟨Z774,Z5066,Z774,Z774⟩,⟨Z1629,(R (R Z6757 u44 44) u108 108),Z1629,Z1629⟩,⟨(R u121 Z2931 121),(R (R (R (R Z7505 u44 44) u82 82) u88 88) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4012 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z807,Z5215,Z807,Z807⟩,⟨(R Z1734 u38 38),(R (R (R Z6822 u44 44) u88 88) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2952 57),(R (R (R (R Z7549 u44 44) u82 82) u108 108) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4400,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5974 u82 82),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2086,(R (R Z6985 u44 44) u108 108),Z2086,Z2086⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R (R Z7824 u44 44) u108 108) u118 118),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u91 Z557 91),Z4732,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R Z6238 u82 82),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),(R Z7142 u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3473⟩,⟨⟨Z703,(R (R Z4825 u8 8) u72 72),Z703,Z703⟩,⟨Z1536,(R (R (R Z6647 u44 44) u108 108) u119 119),Z1536,Z1536⟩,⟨(R (R Z2592 u82 82) u118 118),(R Z7361 u128 128),(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩,Z3747⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z852 u21 21),Z5368,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1813,(R (R (R Z6868 u44 44) u108 108) u128 128),Z1813,Z1813⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7653 u44 44) u88 88) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z326,Z4472,Z326,Z326⟩,⟨Z1154,Z6012,Z1154,Z1154⟩,⟨Z2148,(R (R Z7035 u118 118) u128 128),Z2148,Z2148⟩,Z3317⟩,⟨⟨(R Z613 u108 108),(R (R Z4753 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1404 27),(R (R Z6354 u82 82) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R (R Z7181 u44 44) u108 108),Z2388,Z2388⟩,Z3551⟩,⟨⟨Z720,(R (R Z4857 u8 8) u72 72),Z720,Z720⟩,⟨Z1553,(R (R Z6704 u118 118) u119 119),Z1553,Z1553⟩,⟨(R u116 Z2687 116),(R Z7425 u88 88),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4216,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z5443,Z936,Z936⟩,⟨(R u116 Z1860 116),Z6907,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3118 57),(R (R Z7713 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z463,Z4556,Z463,Z463⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6090 u118 118),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2214,Z7063,Z2214,Z2214⟩,Z3375⟩,⟨⟨(R Z666 u69 69),(R (R Z4776 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1476,(R (R Z6482 u88 88) u118 118),Z1476,Z1476⟩,⟨Z2430,(R Z7232 u88 88),Z2430,Z2430⟩,Z3613⟩,⟨⟨Z755,(R (R Z4891 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1596 91),(R Z6736 u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7469 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4308,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1013 u52 52),Z5661,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1969 37),Z6940,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z3174,(R Z7757 u119 119),Z3174,Z3174⟩⟩,⟨⟨Z507,Z4628,Z507,Z507⟩,⟨Z1345,(R Z6167 u128 128),Z1345,Z1345⟩,⟨(R u101 Z2310 101),(R (R Z7094 u82 82) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3433⟩,⟨⟨Z683,(R (R Z4804 u8 8) u72 72),Z683,Z683⟩,⟨Z1512,(R (R Z6573 u44 44) u108 108),Z1512,Z1512⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z7292 u119 119) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3654⟩,⟨⟨Z778,Z5077,Z778,Z778⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6762 u119 119),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2935 121),(R Z7512 u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4040 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z816,Z5321,Z816,Z816⟩,⟨(R Z1760 u102 102),(R (R Z6827 u88 88) u119 119),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2956 57),(R (R Z7555 u82 82) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4424,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1107,Z5990,Z1107,Z1107⟩,⟨(R u121 Z2102 121),Z6995,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3265,(R (R (R (R Z7831 u44 44) u108 108) u118 118) u128 128),Z3265,Z3265⟩⟩,⟨⟨Z570,(R (R Z4736 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1390 91),(R Z6290 u128 128),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,(R (R Z7153 u44 44) u108 108),Z2361,Z2361⟩,Z3493⟩,⟨⟨Z707,(R (R Z4832 u8 8) u72 72),Z707,Z707⟩,⟨Z1541,(R (R (R Z6651 u44 44) u108 108) u128 128),Z1541,Z1541⟩,⟨(R u116 Z2623 116),(R (R (R Z7380 u44 44) u108 108) u118 118),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z892,Z5397,Z892,Z892⟩,⟨Z1822,(R Z6875 u118 118),Z1822,Z1822⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7668 u44 44) u88 88) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4504,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1158,(R Z6024 u119 119),Z1158,Z1158⟩,⟨Z2161,Z7043,Z2161,Z2161⟩,Z3327⟩,⟨⟨(R Z617 u108 108),(R (R Z4759 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1424 91),(R (R (R Z6375 u44 44) u82 82) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2398,Z7192,Z2398,Z2398⟩,Z3568⟩,⟨⟨Z726,(R (R Z4867 u8 8) u72 72),Z726,Z726⟩,⟨(R u27 Z1560 27),Z6715,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2693 116),(R (R Z7432 u88 88) u119 119),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4248,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z967 91),Z5462,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1881 37),Z6917,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z3138 121),(R Z7721 u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z478,Z4572,Z478,Z478⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6114 u82 82),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2221 u108 108),Z7071,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3382⟩,⟨⟨Z671,(R (R Z4784 u8 8) u72 72),Z671,Z671⟩,⟨Z1483,Z6510,Z1483,Z1483⟩,⟨Z2434,(R (R Z7250 u44 44) u108 108),Z2434,Z2434⟩,Z3620⟩,⟨⟨Z761,(R (R Z4901 u8 8) u72 72),Z761,Z761⟩,⟨Z1614,Z6742,Z1614,Z1614⟩,⟨Z2824,(R Z7477 u119 119),Z2824,Z2824⟩,Z3841⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4320,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1035 116),Z5786,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1973 37),(R Z6948 u82 82),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3183,(R (R Z7776 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z511,Z4656,Z511,Z511⟩,⟨(R Z1355 u82 82),Z6190,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2317 101),(R (R Z7116 u88 88) u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3443⟩,⟨⟨Z687,(R (R Z4810 u8 8) u72 72),Z687,Z687⟩,⟨Z1519,(R Z6590 u118 118),Z1519,Z1519⟩,⟨Z2537,(R Z7310 u82 82),Z2537,Z2537⟩,Z3666⟩,⟨⟨Z784,Z5146,Z784,Z784⟩,⟨(R (R Z1658 u88 88) u128 128),Z6770,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z2940 121),(R (R Z7519 u82 82) u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u72 72),Z5344,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1771,(R Z6837 u119 119),Z1771,Z1771⟩,⟨(R u121 Z2976 121),(R (R (R Z7565 u82 82) u118 118) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4440,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1111,(R (R Z6003 u44 44) u108 108),Z1111,Z1111⟩,⟨Z2122,(R (R Z7016 u44 44) u108 108),Z2122,Z2122⟩,Z3271⟩,⟨⟨(R Z588 u44 44),(R (R Z4740 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1396 27),Z6310,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,(R Z7162 u128 128),Z2371,Z2371⟩,Z3510⟩,⟨⟨Z711,(R (R Z4847 u8 8) u72 72),Z711,Z711⟩,⟨Z1545,(R Z6670 u128 128),Z1545,Z1545⟩,⟨(R u116 Z2677 116),(R Z7389 u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z898,Z5416,Z898,Z898⟩,⟨(R u104 Z1845 104),(R (R Z6882 u118 118) u128 128),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7673 u88 88),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z4520,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z6046 u82 82),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R Z2165 u108 108),(R Z7050 u118 118),(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z3351⟩,⟨⟨Z634,(R (R Z4765 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1428 91),(R (R Z6390 u82 82) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R Z7201 u128 128),Z2407,Z2407⟩,Z3574⟩,⟨⟨Z732,(R (R Z4876 u8 8) u72 72),Z732,Z732⟩,⟨(R u27 Z1572 27),(R (R Z6724 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2706 37),(R (R Z7446 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4272,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z5487,Z989,Z989⟩,⟨(R (R u37 Z1888 37) u38 38),Z6922,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z3150 121),(R Z7739 u119 119),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z484,Z4592,Z484,Z484⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6141 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),(R Z7079 u118 118),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3388⟩,⟨⟨Z675,(R (R Z4791 u8 8) u72 72),Z675,Z675⟩,⟨Z1500,(R (R Z6541 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2445,(R (R Z7272 u44 44) u108 108),Z2445,Z2445⟩,Z3637⟩,⟨⟨Z768,Z4908,Z768,Z768⟩,⟨Z1622,(R Z6747 u128 128),Z1622,Z1622⟩,⟨(R Z2830 u56 56),(R (R Z7488 u119 119) u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4360,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1072 85),Z5861,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6956 u82 82) u118 118),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R (R Z7781 u44 44) u108 108) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u27 Z528 27),Z4676,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1377 27),(R (R Z6205 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,Z7122,Z2329,Z2329⟩,Z3449⟩,⟨⟨Z691,(R (R Z4814 u8 8) u72 72),Z691,Z691⟩,⟨Z1527,(R (R Z6631 u44 44) u108 108),Z1527,Z1527⟩,⟨Z2551,(R Z7333 u88 88),Z2551,Z2551⟩,Z3707⟩,⟨⟨Z796,Z5176,Z796,Z796⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6778 u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2944 121),(R Z7526 u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26346 ok26346)
